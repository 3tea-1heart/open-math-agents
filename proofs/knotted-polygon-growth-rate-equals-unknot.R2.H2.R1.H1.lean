import OMAReductions.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1
import Mathlib

-- The topological part uses our earlier joining development, R2.H1 (#394031).
-- The proof below allows BOTH factors to vary and recovers their two words.
-- Source: https://github.com/evdimitrov99-coder/open-math-agents/blob/3498401d5d996943c9ba653682ea2b4c5e63396b/proofs/knotted-polygon-growth-rate-equals-unknot.R2.H1.lean

-- Credit: @evdimitrov99-coder
-- Source: https://github.com/csjune/open-math-agents/blob/fd45b8e81478c7377215a21d6c9cff19d5442c22/reductions/knotted-polygon-growth-rate-equals-unknot.R1.lean
-- Rectangle construction by @csjune. Used here with its proof.

/-!
# Knots obtained by replacing a fixed interval of a direction word

We strengthen the classical concatenation lower bound of Soteros, Sumners
and Whittington. Starting from an unknot, insert a variable representative of q
or a rectangular unknot of the same length at the same extreme edge.
The resulting words have identical length and agree outside the insertion.
The paired construction has multiplicity at most 16 times the inserted length.

The topological joining proof is from the earlier work of @evdimitrov99-coder
on this problem. The rectangle lemmas are from @csjune, PR 357393.
The paired construction and the estimates for direction words extend those arguments.
-/

/-!
# Ambient isotopy: basic tools

* `ai_refl`, `ai_symm`, `ai_trans`, `ai_image`
* `ai_of_id_near` : Alexander's trick. A homeomorphism that is the identity near one point is isotopic
  to the identity.
* translations and quarter turns are isotopic to the identity
* `exists_shear` : `x ↦ x + f x • v` is a homeomorphism when `f` does not decrease too fast along `v`
-/

open Set Filter Topology
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

/-- `ℝ³` as in the statement. -/
abbrev E := Fin 3 → ℝ

theorem ai_refl (A : Set E) : AmbientIsotopic A A :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, by simp⟩

theorem ai_symm {A B : Set E} (h : AmbientIsotopic A B) : AmbientIsotopic B A := by
  obtain ⟨h, hc, h0, rfl⟩ := h
  refine ⟨fun t => (h 1).symm.trans (h (unitInterval.symm t)), ?_, ?_, ?_⟩
  · have : Continuous fun p : unitInterval × E => (unitInterval.symm p.1, (h 1).symm p.2) :=
      (unitInterval.continuous_symm.comp continuous_fst).prodMk
        ((h 1).symm.continuous.comp continuous_snd)
    exact hc.comp this
  · ext x : 1
    simp
  · ext x
    simp [h0]

theorem ai_trans {A B C : Set E} (h : AmbientIsotopic A B) (g : AmbientIsotopic B C) :
    AmbientIsotopic A C := by
  obtain ⟨h, hc, h0, rfl⟩ := h
  obtain ⟨g, gc, g0, rfl⟩ := g
  refine ⟨fun t => (h t).trans (g t), ?_, ?_, ?_⟩
  · exact gc.comp (continuous_fst.prodMk hc)
  · ext x : 1
    simp [h0, g0]
  · rw [image_image]
    rfl

/-- Ambient isotopy is carried along by any homeomorphism of `ℝ³`. -/
theorem ai_image (F : E ≃ₜ E) {A B : Set E} (h : AmbientIsotopic A B) :
    AmbientIsotopic (F '' A) (F '' B) := by
  obtain ⟨h, hc, h0, rfl⟩ := h
  refine ⟨fun t => F.symm.trans ((h t).trans F), ?_, ?_, ?_⟩
  · exact F.continuous.comp (hc.comp (continuous_fst.prodMk (F.symm.continuous.comp continuous_snd)))
  · ext x : 1
    simp [h0]
  · rw [image_image, image_image]
    simp

/-- The dilation with centre `c` and factor `t ≠ 0`. -/
noncomputable def dil (c : E) (t : ℝ) (ht : t ≠ 0) : E ≃ₜ E where
  toFun x := c + t • (x - c)
  invFun x := c + t⁻¹ • (x - c)
  left_inv x := by simp [smul_smul, inv_mul_cancel₀ ht]
  right_inv x := by simp [smul_smul, mul_inv_cancel₀ ht]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Alexander's trick: a homeomorphism that is the identity near a point is isotopic to the identity. -/
theorem ai_of_id_near (N : E ≃ₜ E) (c : E) {ε : ℝ} (hε : 0 < ε)
    (hN : ∀ x, ‖x - c‖ < ε → N x = x) (A : Set E) : AmbientIsotopic A (N '' A) := by
  classical
  let h : unitInterval → E ≃ₜ E := fun t =>
    if ht : (t : ℝ) = 0 then Homeomorph.refl _
    else (dil c t ht).trans (N.trans (dil c t ht).symm)
  have hval : ∀ (t : unitInterval) (x : E), (t : ℝ) ≠ 0 →
      h t x = c + (t : ℝ)⁻¹ • (N (c + (t : ℝ) • (x - c)) - c) := by
    intro t x ht
    simp only [h, dif_neg ht]
    rfl
  have hsmall : ∀ (t : unitInterval) (x : E), ‖(t : ℝ) • (x - c)‖ < ε → h t x = x := by
    intro t x hx
    by_cases ht : (t : ℝ) = 0
    · simp only [h, dif_pos ht]
      rfl
    · rw [hval t x ht, hN _ (by simpa using hx)]
      simp [smul_smul, inv_mul_cancel₀ ht]
  refine ⟨h, ?_, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    by_cases ht : (t : ℝ) = 0
    · have hc : Continuous fun p : unitInterval × E => ‖((p.1 : ℝ)) • (p.2 - c)‖ := by fun_prop
      have hev : ∀ᶠ p : unitInterval × E in 𝓝 (t, x), ‖((p.1 : ℝ)) • (p.2 - c)‖ < ε := by
        apply hc.continuousAt.eventually_lt continuousAt_const
        simpa [ht] using hε
      have : (fun p : unitInterval × E => h p.1 p.2) =ᶠ[𝓝 (t, x)] fun p => p.2 :=
        hev.mono fun p hp => hsmall p.1 p.2 hp
      exact continuousAt_snd.congr this.symm
    · have hev : ∀ᶠ p : unitInterval × E in 𝓝 (t, x), (p.1 : ℝ) ≠ 0 :=
        (continuous_subtype_val.comp continuous_fst).continuousAt.eventually_ne ht
      have hc : ContinuousAt (fun p : unitInterval × E =>
          c + (p.1 : ℝ)⁻¹ • (N (c + (p.1 : ℝ) • (p.2 - c)) - c)) (t, x) := by
        have h1 : ContinuousAt (fun p : unitInterval × E => (p.1 : ℝ)⁻¹) (t, x) :=
          (continuous_subtype_val.comp continuous_fst).continuousAt.inv₀ ht
        have h2 : Continuous fun p : unitInterval × E => N (c + (p.1 : ℝ) • (p.2 - c)) - c :=
          (N.continuous.comp (by fun_prop)).sub continuous_const
        exact continuousAt_const.add (h1.smul h2.continuousAt)
      exact hc.congr (hev.mono fun p hp => (hval p.1 p.2 hp).symm)
  · simp only [h]
    simp
  · congr 1
    funext x
    rw [hval 1 x (by simp)]
    simp

/-- Translations are isotopic to the identity. -/
theorem ai_translate (v : E) (A : Set E) : AmbientIsotopic A ((fun x => x + v) '' A) := by
  refine ⟨fun t => Homeomorph.addRight ((t : ℝ) • v), ?_, ?_, ?_⟩
  · change Continuous fun p : unitInterval × E => p.2 + (p.1 : ℝ) • v
    fun_prop
  · ext x : 1
    simp
  · simp

/-- Rotation about the axis of coordinate `0`. -/
noncomputable def rot (θ : ℝ) : E ≃ₜ E where
  toFun x := ![x 0, Real.cos θ * x 1 - Real.sin θ * x 2, Real.sin θ * x 1 + Real.cos θ * x 2]
  invFun x := ![x 0, Real.cos θ * x 1 + Real.sin θ * x 2, -Real.sin θ * x 1 + Real.cos θ * x 2]
  left_inv x := by
    have := Real.sin_sq_add_cos_sq θ
    ext i
    fin_cases i
    · simp
    · simp; linear_combination (x 1) * this
    · simp; linear_combination (x 2) * this
  right_inv x := by
    have := Real.sin_sq_add_cos_sq θ
    ext i
    fin_cases i
    · simp
    · simp; linear_combination (x 1) * this
    · simp; linear_combination (x 2) * this
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop

/-- The quarter turn `(x₀, x₁, x₂) ↦ (x₀, -x₂, x₁)`. -/
noncomputable def turn : E ≃ₜ E where
  toFun x := ![x 0, -x 2, x 1]
  invFun x := ![x 0, x 2, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  continuous_invFun := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop

theorem turn_apply (x : E) : turn x = ![x 0, -x 2, x 1] := rfl

theorem ai_turn (A : Set E) : AmbientIsotopic A (turn '' A) := by
  refine ⟨fun t => rot ((t : ℝ) * (Real.pi / 2)), ?_, ?_, ?_⟩
  · change Continuous fun p : unitInterval × E =>
      (![p.2 0, Real.cos ((p.1 : ℝ) * (Real.pi / 2)) * p.2 1 - Real.sin ((p.1 : ℝ) * (Real.pi / 2)) * p.2 2,
        Real.sin ((p.1 : ℝ) * (Real.pi / 2)) * p.2 1 + Real.cos ((p.1 : ℝ) * (Real.pi / 2)) * p.2 2] : E)
    refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · ext x i
    fin_cases i <;> simp [rot]
  · congr 1
    funext x
    ext i
    fin_cases i <;> simp [rot, turn]

/-- A continuous proper bijection of `ℝ³` is a homeomorphism. -/
theorem exists_homeo_of_proper (N : E → E) (hc : Continuous N) (hb : Function.Bijective N)
    (hp : Tendsto N (cocompact E) (cocompact E)) : ∃ H : E ≃ₜ E, ∀ x, H x = N x := by
  have hcl : IsClosedMap N := (isProperMap_iff_tendsto_cocompact.2 ⟨hc, hp⟩).isClosedMap
  exact ⟨(Equiv.ofBijective N hb).toHomeomorphOfContinuousClosed hc hcl, fun x => rfl⟩

theorem tendsto_cocompact_of_bdd (N : E → E) {C : ℝ} (h : ∀ x, ‖N x - x‖ ≤ C) :
    Tendsto N (cocompact E) (cocompact E) := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
  have h1 : Tendsto (fun x : E => ‖x‖ - C) (comap norm atTop) atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_comap
  refine tendsto_atTop_mono (fun x => ?_) h1
  have h2 : ‖x‖ ≤ ‖N x‖ + ‖N x - x‖ := by
    calc ‖x‖ = ‖N x - (N x - x)‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  simp only [Function.comp]
  linarith [h x]

/-- Shear lemma: `x ↦ x + f x • v` is a homeomorphism if `f` is continuous and bounded and decreases
along `v` with slope at most `κ < 1`. -/
theorem exists_shear (v : E) (f : E → ℝ) (hf : Continuous f) {C κ : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hκ : κ < 1) (hm : ∀ x t, 0 ≤ t → f x - κ * t ≤ f (x + t • v)) :
    ∃ H : E ≃ₜ E, ∀ x, H x = x + f x • v := by
  apply exists_homeo_of_proper
  · fun_prop
  · constructor
    · intro x y hxy
      have key : ∀ x y : E, x + f x • v = y + f y • v → 0 ≤ f x - f y → x = y := by
        intro x y h h0
        have hy : y = x + (f x - f y) • v := by
          rw [sub_smul, ← add_sub_assoc, h, add_sub_cancel_right]
        have h1 := hm x (f x - f y) h0
        rw [← hy] at h1
        have h2 : f x - f y = 0 := by nlinarith
        rw [hy, h2]; simp
      rcases le_total 0 (f x - f y) with h | h
      · exact key x y hxy h
      · exact (key y x hxy.symm (by linarith)).symm
    · intro y
      have hs : Function.Surjective fun g : ℝ => g - f (y - g • v) := by
        apply Continuous.surjective
        · fun_prop
        · refine tendsto_atTop_mono (fun g => ?_) (tendsto_atTop_add_const_right atTop (-C) tendsto_id)
          have := (abs_le.1 (hC (y - g • v))).2
          simp only [id]; linarith
        · refine tendsto_atBot_mono (fun g => ?_) (tendsto_atBot_add_const_right atBot C tendsto_id)
          have := (abs_le.1 (hC (y - g • v))).1
          simp only [id]; linarith
      obtain ⟨g, hg⟩ := hs 0
      refine ⟨y - g • v, ?_⟩
      have : f (y - g • v) = g := by
        have hg' : g - f (y - g • v) = 0 := hg
        linarith
      simp [this]
  · apply tendsto_cocompact_of_bdd (C := C * ‖v‖)
    intro x
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg v)

end KnotLB

/-!
# Radial maps and straightening of long curves

`exists_straighten`: let `V` be a closed cone and `L` a closed set that agrees with `V` far out. If some
homeomorphism takes `L` to `V`, then so does one that is the identity far out. The proof is Morton
Brown's shrinking argument: a big ball is shrunk to a point of `L` by homeomorphisms preserving `L`.
-/

open Set Filter Topology

namespace KnotLB

/-- `x ↦ c (N x) • x` is a homeomorphism if `c'` provides the inverse scaling. -/
theorem exists_scale (N : E → ℝ) (hh : ∀ (s : ℝ) x, 0 < s → N (s • x) = s * N x)
    (c c' : ℝ → ℝ) (hc : Continuous fun x => c (N x)) (hc' : Continuous fun x => c' (N x))
    (h0 : ∀ x, 0 < c (N x)) (h0' : ∀ x, 0 < c' (N x))
    (h1 : ∀ x, c' (c (N x) * N x) * c (N x) = 1)
    (h2 : ∀ x, c (c' (N x) * N x) * c' (N x) = 1) :
    ∃ H : E ≃ₜ E, (∀ x, H x = c (N x) • x) ∧ ∀ x, H.symm x = c' (N x) • x := by
  refine ⟨⟨⟨fun x => c (N x) • x, fun x => c' (N x) • x, fun x => ?_, fun x => ?_⟩, ?_, ?_⟩,
    fun x => rfl, fun x => rfl⟩
  · simp only [hh _ _ (h0 x), smul_smul, h1, one_smul]
  · simp only [hh _ _ (h0' x), smul_smul, h2, one_smul]
  · exact hc.smul continuous_id
  · exact hc'.smul continuous_id

/-- A set invariant under positive dilations. -/
structure Cone (V : Set E) : Prop where
  zero : (0 : E) ∈ V
  smul : ∀ (t : ℝ) (x : E), 0 < t → (t • x ∈ V ↔ x ∈ V)

private lemma sig_pos {κ r t : ℝ} (hκ : 0 < κ) (hr : 0 < r) : 0 < κ + (1 - κ) * r / max t r := by
  have hm : 0 < max t r := lt_max_of_lt_right hr
  have : κ + (1 - κ) * r / max t r = (κ * (max t r - r) + r) / max t r := by field_simp; ring
  rw [this]
  have h2 : 0 ≤ max t r - r := by linarith [le_max_right t r]
  positivity

private lemma sig_inv {κ r t : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    (κ⁻¹ + (1 - κ⁻¹) * r / max ((κ + (1 - κ) * r / max t r) * t) r) * (κ + (1 - κ) * r / max t r) = 1 := by
  rcases le_total t r with h | h
  · have : κ + (1 - κ) * r / max t r = 1 := by rw [max_eq_right h]; field_simp; ring
    rw [this, one_mul, max_eq_right h]; field_simp; ring
  · have ht : 0 < t := lt_of_lt_of_le hr h
    have e : (κ + (1 - κ) * r / max t r) * t = κ * t + (1 - κ) * r := by
      rw [max_eq_left h]; field_simp
    have hu : r ≤ κ * t + (1 - κ) * r := by nlinarith
    have hu0 : 0 < κ * t + (1 - κ) * r := lt_of_lt_of_le hr hu
    have a1 : κ + (1 - κ) * r / t = (κ * t + (1 - κ) * r) / t := by field_simp
    have a2 : κ⁻¹ + (1 - κ⁻¹) * r / (κ * t + (1 - κ) * r) = t / (κ * t + (1 - κ) * r) := by
      rw [eq_div_iff hu0.ne', add_mul, div_mul_cancel₀ _ hu0.ne']
      field_simp
      ring
    rw [e, max_eq_left hu, max_eq_left h, a1, a2, div_mul_div_comm, mul_comm t, div_self (by positivity)]

/-- A radial homeomorphism that is the identity on the ball of radius `r` and has slope `κ` outside. -/
theorem exists_sigma {κ r : ℝ} (hκ : 0 < κ) (hr : 0 < r) :
    ∃ H : E ≃ₜ E, (∀ x, ∃ c : ℝ, 0 < c ∧ H x = c • x) ∧ (∀ x, ‖x‖ ≤ r → H x = x) ∧
      ∀ x, r ≤ ‖x‖ → ‖H x‖ = κ * ‖x‖ + (1 - κ) * r := by
  have hcont : ∀ κ : ℝ, Continuous fun x : E => κ + (1 - κ) * r / max ‖x‖ r := fun κ => by
    refine continuous_const.add (continuous_const.div (continuous_norm.max continuous_const) ?_)
    exact fun x => (lt_max_of_lt_right hr).ne'
  obtain ⟨H, hH, -⟩ := exists_scale (fun x => ‖x‖)
    (fun s x hs => by simp [norm_smul, abs_of_pos hs])
    (fun t => κ + (1 - κ) * r / max t r) (fun t => κ⁻¹ + (1 - κ⁻¹) * r / max t r)
    (hcont κ) (hcont κ⁻¹) (fun x => sig_pos hκ hr) (fun x => sig_pos (inv_pos.2 hκ) hr)
    (fun x => sig_inv hκ hr)
    (fun x => by have := sig_inv (t := ‖x‖) (inv_pos.2 hκ) hr; rwa [inv_inv] at this)
  refine ⟨H, fun x => ⟨_, sig_pos hκ hr, hH x⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hH, max_eq_right hx]
    have : κ + (1 - κ) * r / r = 1 := by field_simp; ring
    rw [this, one_smul]
  · have hx0 : 0 < ‖x‖ := lt_of_lt_of_le hr hx
    rw [hH, norm_smul, Real.norm_eq_abs, abs_of_pos (sig_pos hκ hr), max_eq_left hx]
    field_simp

private lemma the_den {l D t : ℝ} (hl : 0 < l) (hD : 0 < D) (ht : 0 ≤ t) :
    0 < D - (1 - l) * min t D := by
  have h1 : 0 ≤ min t D := le_min ht hD.le
  have h2 : min t D ≤ D := min_le_right _ _
  rcases h1.eq_or_lt with h | h
  · rw [← h]; linarith
  · nlinarith

private lemma the_inv {l D t : ℝ} (hl : 0 < l) (hD : 0 < D) (ht : 0 ≤ t) :
    (l⁻¹ * D / (D - (1 - l⁻¹) * min (l * D / (D - (1 - l) * min t D) * t) D)) *
      (l * D / (D - (1 - l) * min t D)) = 1 := by
  rcases le_total D t with h | h
  · have : l * D / (D - (1 - l) * min t D) = 1 := by
      rw [min_eq_right h]
      have : D - (1 - l) * D = l * D := by ring
      rw [this, div_self (by positivity)]
    rw [this, one_mul, min_eq_right h]
    have : D - (1 - l⁻¹) * D = l⁻¹ * D := by ring
    rw [this, div_self (by positivity), one_mul]
  · have hq := the_den hl hD ht
    rw [min_eq_left h] at hq ⊢
    have hu : l * D / (D - (1 - l) * t) * t ≤ D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hq]
      nlinarith
    rw [min_eq_left hu]
    have e : D - (1 - l⁻¹) * (l * D / (D - (1 - l) * t) * t) = D ^ 2 / (D - (1 - l) * t) := by
      field_simp
      ring
    rw [e]
    field_simp

/-- A radial homeomorphism that squeezes the ball of radius `D / 2` into the ball of radius `η` and is
the identity outside the ball of radius `D`. -/
theorem exists_theta {D η : ℝ} (hD : 0 < D) (hη : 0 < η) :
    ∃ H : E ≃ₜ E, (∀ x, ∃ c : ℝ, 0 < c ∧ H x = c • x) ∧ (∀ x, D ≤ ‖x‖ → H x = x) ∧
      ∀ x, ‖x‖ ≤ D / 2 → ‖H x‖ ≤ η := by
  set l : ℝ := min 1 (η / D) with hl
  have hl0 : 0 < l := lt_min one_pos (by positivity)
  have hl1 : l ≤ 1 := min_le_left _ _
  have hl2 : l * D ≤ η := by
    have : l ≤ η / D := min_le_right _ _
    rwa [le_div_iff₀ hD] at this
  have hcont : ∀ l : ℝ, 0 < l → Continuous fun x : E => l * D / (D - (1 - l) * min ‖x‖ D) :=
    fun l hl => by
      refine continuous_const.div (by fun_prop) fun x => (the_den hl hD (norm_nonneg x)).ne'
  have hpos : ∀ (l : ℝ), 0 < l → ∀ x : E, 0 < l * D / (D - (1 - l) * min ‖x‖ D) := fun l hl x =>
    div_pos (by positivity) (the_den hl hD (norm_nonneg x))
  obtain ⟨H, hH, -⟩ := exists_scale (fun x => ‖x‖)
    (fun s x hs => by simp [norm_smul, abs_of_pos hs])
    (fun t => l * D / (D - (1 - l) * min t D)) (fun t => l⁻¹ * D / (D - (1 - l⁻¹) * min t D))
    (hcont l hl0) (hcont l⁻¹ (inv_pos.2 hl0)) (hpos l hl0) (hpos l⁻¹ (inv_pos.2 hl0))
    (fun x => the_inv hl0 hD (norm_nonneg x))
    (fun x => by
      have := the_inv (inv_pos.2 hl0) hD (norm_nonneg x); rwa [inv_inv] at this)
  refine ⟨H, fun x => ⟨_, hpos l hl0 x, hH x⟩, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hH, min_eq_right hx]
    have : D - (1 - l) * D = l * D := by ring
    rw [this, div_self (by positivity), one_smul]
  · have hx' : ‖x‖ ≤ D := by linarith
    rw [hH, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos l hl0 x), min_eq_left hx']
    have hd := the_den hl0 hD (norm_nonneg x)
    rw [min_eq_left hx'] at hd
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    have hn := norm_nonneg x
    have h3 : D / 2 ≤ D - (1 - l) * ‖x‖ := by nlinarith
    have h4 : l * D * ‖x‖ ≤ η * (D / 2) := by
      apply mul_le_mul hl2 hx hn hη.le
    nlinarith

end KnotLB

/-!
# Straightening a long curve by a compactly supported homeomorphism
-/

open Set Filter Topology

namespace KnotLB

/-- The limit of a shrinking sequence of homeomorphisms collapses the ball of radius `R` to one point of
`L` and is injective elsewhere. -/
theorem exists_collapse {L : Set E} (hL : IsClosed L) {R : ℝ} (hR : 0 < R)
    (Ψ : ℕ → E ≃ₜ E) (r : ℕ → ℝ) (h0 : ∀ x, Ψ 0 x = x)
    (hr : ∀ n, R < r n) (hdec : ∀ n, r (n + 1) < r n) (hlim : ∀ n, r (n + 1) ≤ R + (1 / 2) ^ n)
    (hP : ∀ n x, x ∈ L ↔ Ψ n x ∈ L)
    (hout : ∀ n x, r n ≤ ‖x‖ → Ψ (n + 1) x = Ψ n x)
    (hin : ∀ n x, ‖x‖ ≤ r n → ∃ y, ‖y‖ ≤ r n ∧ Ψ (n + 1) x = Ψ n y)
    (hsm : ∀ n, ∃ l ∈ L, ∀ x, ‖x‖ ≤ r (n + 1) → dist (Ψ (n + 1) x) l ≤ (1 / 2) ^ n) :
    ∃ Φ : E → E, Continuous Φ ∧ Function.Surjective Φ ∧ (∀ x, r 0 ≤ ‖x‖ → Φ x = x) ∧
      (∀ x, ‖x‖ ≤ R → Φ x = Φ 0) ∧ Φ 0 ∈ L ∧ (∀ x, R < ‖x‖ → Φ x ≠ Φ 0) ∧
      (∀ x y, R < ‖x‖ → R < ‖y‖ → Φ x = Φ y → x = y) ∧ ∀ x, R < ‖x‖ → (x ∈ L ↔ Φ x ∈ L) := by
  have hanti : Antitone r := antitone_nat_of_succ_le fun n => (hdec n).le
  have hstep : ∀ x n, dist (Ψ (n + 1) x) (Ψ (n + 1 + 1) x) ≤ 2 * (1 / 2) ^ n := by
    intro x n
    rcases le_total (r (n + 1)) ‖x‖ with h | h
    · rw [hout (n + 1) x h, dist_self]; positivity
    · obtain ⟨y, hy, e⟩ := hin (n + 1) x h
      obtain ⟨l, -, hl⟩ := hsm n
      rw [e]
      calc dist (Ψ (n + 1) x) (Ψ (n + 1) y) ≤ dist (Ψ (n + 1) x) l + dist (Ψ (n + 1) y) l :=
            dist_triangle_right _ _ _
        _ ≤ (1 / 2) ^ n + (1 / 2) ^ n := add_le_add (hl x h) (hl y hy)
        _ = 2 * (1 / 2) ^ n := by ring
  have hhalf : (1 / 2 : ℝ) < 1 := by norm_num
  choose Φ hΦ using fun x => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (1 / 2) 2 hhalf (hstep x))
  have hdist : ∀ x n, dist (Ψ (n + 1) x) (Φ x) ≤ 4 * (1 / 2) ^ n := by
    intro x n
    have := dist_le_of_le_geometric_of_tendsto (1 / 2) 2 hhalf (hstep x) (hΦ x) n
    calc _ ≤ _ := this
      _ = 4 * (1 / 2) ^ n := by ring
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) hhalf
  have hcont : Continuous Φ := by
    have hu : TendstoUniformly (fun n x => Ψ (n + 1) x) Φ atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have h4 : Tendsto (fun n : ℕ => 4 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
        simpa using hpow.const_mul 4
      filter_upwards [h4.eventually_lt_const hε] with n hn x
      rw [dist_comm]
      exact lt_of_le_of_lt (hdist x n) hn
    exact hu.continuous (Frequently.of_forall fun n => (Ψ (n + 1)).continuous)
  -- far from the ball the sequence is eventually constant
  have hconst : ∀ n x, r n ≤ ‖x‖ → ∀ m, n ≤ m → Ψ m x = Ψ n x := by
    intro n x hx m hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [hout m x ((hanti hm).trans hx), ih]
  have h1 : ∀ n x, r n ≤ ‖x‖ → Φ x = Ψ n x := by
    intro n x hx
    refine tendsto_nhds_unique (hΦ x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hconst n x hx (m + 1) (by omega)).symm
  have h2 : ∀ x, ‖x‖ ≤ R → Φ x = Φ 0 := by
    intro x hx
    have hb : ∀ n, dist (Ψ (n + 1) x) (Ψ (n + 1) 0) ≤ 2 * (1 / 2) ^ n := by
      intro n
      obtain ⟨l, -, hl⟩ := hsm n
      have a := hl x (hx.trans (hr _).le)
      have b := hl 0 (by simpa using (hR.trans (hr _)).le)
      calc _ ≤ _ := dist_triangle_right _ _ l
        _ ≤ 2 * (1 / 2) ^ n := by linarith
    have hz : Tendsto (fun n => dist (Ψ (n + 1) x) (Ψ (n + 1) 0)) atTop (𝓝 0) :=
      squeeze_zero (fun _ => dist_nonneg) hb (by simpa using hpow.const_mul 2)
    exact dist_eq_zero.1 (tendsto_nhds_unique ((hΦ x).dist (hΦ 0)) hz)
  have hnest : ∀ n m, n ≤ m → ∀ x, ‖x‖ ≤ r n → ∃ y, ‖y‖ ≤ r n ∧ Ψ m x = Ψ n y := by
    intro n m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun x hx => ⟨x, hx, rfl⟩
    | succ m hm ih =>
      intro x hx
      rcases le_total (r m) ‖x‖ with h | h
      · rw [hout m x h]; exact ih x hx
      · obtain ⟨y, hy, e⟩ := hin m x h
        rw [e]
        exact ih y (hy.trans (hanti hm))
  have hc : ∀ n, ∃ y, ‖y‖ ≤ r n ∧ Φ 0 = Ψ n y := by
    intro n
    have hcl : IsClosed (Ψ n '' Metric.closedBall 0 (r n)) :=
      ((isCompact_closedBall _ _).image (Ψ n).continuous).isClosed
    have hmem : Φ 0 ∈ Ψ n '' Metric.closedBall 0 (r n) := by
      refine hcl.mem_of_tendsto (hΦ 0) ?_
      filter_upwards [eventually_ge_atTop n] with m hm
      obtain ⟨y, hy, e⟩ := hnest n (m + 1) (by omega) 0 (by simpa using (hR.trans (hr n)).le)
      exact ⟨y, by simpa using hy, e.symm⟩
    obtain ⟨y, hy, e⟩ := hmem
    exact ⟨y, by simpa using hy, e.symm⟩
  have hfind : ∀ δ : ℝ, 0 < δ → ∃ n, r (n + 1) < R + δ ∧ 2 * (1 / 2 : ℝ) ^ n < δ := by
    intro δ hδ
    have h2' : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
      simpa using hpow.const_mul 2
    obtain ⟨n, hn⟩ := (h2'.eventually_lt_const hδ).exists
    refine ⟨n, ?_, hn⟩
    have := hlim n
    have hp : (0 : ℝ) < (1 / 2) ^ n := by positivity
    linarith
  have h3 : ∀ x : E, R < ‖x‖ → ∃ n, r n < ‖x‖ := by
    intro x hx
    obtain ⟨n, hn, -⟩ := hfind (‖x‖ - R) (by linarith)
    exact ⟨n + 1, by linarith⟩
  refine ⟨Φ, hcont, ?_, ?_, h2, ?_, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y = Φ 0
    · exact ⟨0, hy.symm⟩
    obtain ⟨n, -, hn⟩ := hfind (dist y (Φ 0)) (dist_pos.2 hy)
    refine ⟨(Ψ (n + 1)).symm y, ?_⟩
    rcases le_total (r (n + 1)) ‖(Ψ (n + 1)).symm y‖ with h | h
    · rw [h1 _ _ h]; simp
    · exfalso
      obtain ⟨l, -, hl⟩ := hsm n
      have a := hl _ h
      obtain ⟨z, hz, e⟩ := hc (n + 1)
      have b := hl _ hz
      rw [← e] at b
      simp only [Homeomorph.apply_symm_apply] at a
      have := dist_triangle_right y (Φ 0) l
      linarith
  · intro x hx
    rw [h1 0 x hx, h0]
  · refine hL.mem_of_tendsto (x := Φ 0) (b := atTop) (f := fun n => Classical.choose (hsm n)) ?_
      (Eventually.of_forall fun n => (Classical.choose_spec (hsm n)).1)
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hpow
    obtain ⟨z, hz, e⟩ := hc (n + 1)
    have := (Classical.choose_spec (hsm n)).2 z hz
    rwa [e, dist_comm]
  · intro x hx e
    obtain ⟨n, hn⟩ := h3 x hx
    obtain ⟨z, hz, e'⟩ := hc n
    rw [h1 n x hn.le, e'] at e
    rw [(Ψ n).injective e] at hn
    linarith
  · intro x y hx hy e
    obtain ⟨n, hn⟩ := h3 x hx
    obtain ⟨m, hm⟩ := h3 y hy
    rw [h1 (max n m) x ((hanti (le_max_left _ _)).trans hn.le),
      h1 (max n m) y ((hanti (le_max_right _ _)).trans hm.le)] at e
    exact (Ψ _).injective e
  · intro x hx
    obtain ⟨n, hn⟩ := h3 x hx
    rw [h1 n x hn.le]
    exact hP n x

/-- One shrinking step. -/
theorem exists_shrink {V L : Set E} (hV : Cone V) {R : ℝ} (hR : 0 < R)
    (hLV : ∀ x, R ≤ ‖x‖ → (x ∈ L ↔ x ∈ V)) (k : E ≃ₜ E) (hk : ∀ x, x ∈ L ↔ k x ∈ V)
    (Ψ : E ≃ₜ E) {r ε : ℝ} (hr : R < r) (hε : 0 < ε) :
    ∃ (ψ : E ≃ₜ E) (r' : ℝ) (l : E), R < r' ∧ r' < r ∧ r' ≤ R + ε ∧ l ∈ L ∧
      (∀ x, r ≤ ‖x‖ → ψ x = x) ∧ (∀ x, x ∈ L ↔ ψ x ∈ L) ∧
      ∀ x, ‖x‖ ≤ r' → dist (Ψ (ψ x)) (Ψ l) ≤ ε := by
  set r' : ℝ := min ((R + r) / 2) (R + ε) with hr'
  have h1 : R < r' := lt_min (by linarith) (by linarith)
  have h2 : r' < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h0 : 0 < r' := hR.trans h1
  obtain ⟨S, hS⟩ := (isCompact_closedBall (0 : E) r').exists_bound_of_continuousOn k.continuous.continuousOn
  set D : ℝ := 2 * max S 1 with hD
  have hD0 : 0 < D := by have := le_max_right S 1; linarith
  obtain ⟨S₂, hS₂⟩ :=
    (isCompact_closedBall (0 : E) D).exists_bound_of_continuousOn k.symm.continuous.continuousOn
  set S' : ℝ := max S₂ r' + 1 with hS'
  have hS'1 : r' < S' := by have := le_max_right S₂ r'; linarith
  have hS'2 : S₂ < S' := by have := le_max_left S₂ r'; linarith
  set κ : ℝ := (r - r') / (S' - r') with hκ
  have hκ0 : 0 < κ := div_pos (by linarith) (by linarith)
  have hκe : κ * (S' - r') = r - r' := div_mul_cancel₀ _ (by linarith)
  obtain ⟨σ, hσc, hσi, hσo⟩ := exists_sigma hκ0 h0
  have hσL : ∀ x, x ∈ L ↔ σ x ∈ L := by
    intro x
    rcases le_total ‖x‖ r' with h | h
    · rw [hσi x h]
    · obtain ⟨c, hc, e⟩ := hσc x
      have hn : R ≤ ‖σ x‖ := by rw [hσo x h]; nlinarith
      rw [hLV x (h1.le.trans h), hLV _ hn, e, hV.smul c x hc]
  have hF : Continuous fun y => Ψ (σ (k.symm y)) :=
    Ψ.continuous.comp (σ.continuous.comp k.symm.continuous)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.continuous_iff.1 hF 0 ε hε
  obtain ⟨θ, hθc, hθo, hθi⟩ := exists_theta hD0 (half_pos hδ)
  refine ⟨σ.symm.trans (k.trans (θ.trans (k.symm.trans σ))), r', σ (k.symm 0), h1, h2,
    min_le_right _ _, ?_, ?_, ?_, ?_⟩
  · rw [← hσL, hk]; simpa using hV.zero
  · intro x hx
    simp only [Homeomorph.trans_apply]
    have hb : D ≤ ‖k (σ.symm x)‖ := by
      by_contra hcon
      push Not at hcon
      have a : ‖σ.symm x‖ < S' := by
        have := hS₂ (k (σ.symm x)) (by simpa using hcon.le)
        simp only [Homeomorph.symm_apply_apply] at this
        linarith
      rcases le_total ‖σ.symm x‖ r' with h | h
      · have := hσi _ h
        rw [Homeomorph.apply_symm_apply] at this
        rw [← this] at h
        linarith
      · have := hσo _ h
        rw [Homeomorph.apply_symm_apply] at this
        nlinarith
    rw [hθo _ hb]
    simp
  · intro x
    simp only [Homeomorph.trans_apply]
    rw [← hσL (k.symm _), hk (k.symm _), Homeomorph.apply_symm_apply]
    obtain ⟨c, hc, e⟩ := hθc (k (σ.symm x))
    rw [e, hV.smul c _ hc, ← hk, hσL (σ.symm x), Homeomorph.apply_symm_apply]
  · intro x hx
    simp only [Homeomorph.trans_apply]
    have e : σ.symm x = x := by rw [Homeomorph.symm_apply_eq, hσi x hx]
    have hb : ‖k x‖ ≤ D / 2 := by
      have := hS x (by simpa using hx)
      have := le_max_left S 1
      rw [hD]; linarith
    rw [e]
    refine (hδ' _ ?_).le
    rw [dist_zero_right]
    have := hθi _ hb
    linarith

/-- Two proper surjections with the same fibres differ by a homeomorphism. -/
theorem exists_homeo_of_fibres (Φ ρ : E → E) (hΦ : Continuous Φ) (hρ : Continuous ρ)
    (sΦ : Function.Surjective Φ) (sρ : Function.Surjective ρ)
    (pΦ : Tendsto Φ (cocompact E) (cocompact E)) (pρ : Tendsto ρ (cocompact E) (cocompact E))
    (hf : ∀ x y, Φ x = Φ y ↔ ρ x = ρ y) : ∃ F : E ≃ₜ E, ∀ x, F (Φ x) = ρ x := by
  have qΦ : IsQuotientMap Φ :=
    (isProperMap_iff_tendsto_cocompact.2 ⟨hΦ, pΦ⟩).isClosedMap.isQuotientMap hΦ sΦ
  have qρ : IsQuotientMap ρ :=
    (isProperMap_iff_tendsto_cocompact.2 ⟨hρ, pρ⟩).isClosedMap.isQuotientMap hρ sρ
  have e1 : ∀ x, ρ (Function.surjInv sΦ (Φ x)) = ρ x := fun x =>
    (hf _ _).1 (Function.surjInv_eq sΦ (Φ x))
  have e2 : ∀ x, Φ (Function.surjInv sρ (ρ x)) = Φ x := fun x =>
    (hf _ _).2 (Function.surjInv_eq sρ (ρ x))
  refine ⟨⟨⟨fun y => ρ (Function.surjInv sΦ y), fun y => Φ (Function.surjInv sρ y), ?_, ?_⟩, ?_, ?_⟩, e1⟩
  · intro y
    obtain ⟨x, rfl⟩ := sΦ y
    simp only [e1, e2]
  · intro y
    obtain ⟨x, rfl⟩ := sρ y
    simp only [e1, e2]
  · rw [qΦ.continuous_iff]
    exact hρ.congr fun x => (e1 x).symm
  · rw [qρ.continuous_iff]
    exact hΦ.congr fun x => (e2 x).symm

/-- The straightening lemma. -/
theorem exists_straighten {V L : Set E} (hV : Cone V) (hL : IsClosed L) {R : ℝ} (hR : 0 < R)
    (hLV : ∀ x, R ≤ ‖x‖ → (x ∈ L ↔ x ∈ V)) (k : E ≃ₜ E) (hk : ∀ x, x ∈ L ↔ k x ∈ V) :
    ∃ (F : E ≃ₜ E) (R' : ℝ), 0 < R' ∧ (∀ x, R' ≤ ‖x‖ → F x = x) ∧ ∀ x, x ∈ L ↔ F x ∈ V := by
  classical
  let St := {p : (E ≃ₜ E) × ℝ // R < p.2 ∧ ∀ x, x ∈ L ↔ p.1 x ∈ L}
  have step : ∀ (n : ℕ) (s : St), ∃ s' : St, s'.1.2 < s.1.2 ∧ s'.1.2 ≤ R + (1 / 2) ^ n ∧
      (∀ x, s.1.2 ≤ ‖x‖ → s'.1.1 x = s.1.1 x) ∧
      (∀ x, ‖x‖ ≤ s.1.2 → ∃ y, ‖y‖ ≤ s.1.2 ∧ s'.1.1 x = s.1.1 y) ∧
      ∃ l ∈ L, ∀ x, ‖x‖ ≤ s'.1.2 → dist (s'.1.1 x) l ≤ (1 / 2) ^ n := by
    rintro n ⟨⟨Ψ, r⟩, hr, hΨ⟩
    obtain ⟨ψ, r', l, a1, a2, a3, a4, a5, a6, a7⟩ :=
      exists_shrink hV hR hLV k hk Ψ hr (ε := (1 / 2) ^ n) (by positivity)
    refine ⟨⟨(ψ.trans Ψ, r'), a1, fun x => ?_⟩, a2, a3, fun x hx => ?_, fun x hx => ?_,
      Ψ l, (hΨ l).1 a4, a7⟩
    · rw [a6 x, hΨ (ψ x)]; rfl
    · change Ψ (ψ x) = Ψ x
      rw [a5 x hx]
    · refine ⟨ψ x, ?_, rfl⟩
      by_contra hcon
      push Not at hcon
      have := ψ.injective (a5 _ hcon.le)
      change r < ‖ψ x‖ at hcon
      rw [this] at hcon
      exact absurd hx (not_le.2 hcon)
  choose nxt hnxt using step
  let s : ℕ → St := fun n => Nat.rec ⟨(Homeomorph.refl E, R + 1), by simp, fun x => by simp⟩
    (fun n s => nxt n s) n
  obtain ⟨Φ, c1, c2, c3, c4, c5, c6, c7, c8⟩ := exists_collapse hL hR (fun n => (s n).1.1)
    (fun n => (s n).1.2) (fun x => rfl) (fun n => (s n).2.1) (fun n => (hnxt n (s n)).1)
    (fun n => (hnxt n (s n)).2.1) (fun n => (s n).2.2) (fun n => (hnxt n (s n)).2.2.1)
    (fun n => (hnxt n (s n)).2.2.2.1) (fun n => (hnxt n (s n)).2.2.2.2)
  -- the standard radial collapse
  let c : ℝ → ℝ := fun t => min 1 (2 - 2 * R / max t R)
  have hmax : ∀ t, 0 < max t R := fun t => lt_max_of_lt_right hR
  have hcc : Continuous c := by
    refine continuous_const.min (continuous_const.sub (continuous_const.div (by fun_prop) ?_))
    exact fun t => (hmax t).ne'
  have hc0 : ∀ t, t ≤ R → c t = 0 := by
    intro t ht
    have : 2 - 2 * R / max t R = 0 := by rw [max_eq_right ht]; field_simp; ring
    simp only [c, this]; norm_num
  have hc1 : ∀ t, 2 * R ≤ t → c t = 1 := by
    intro t ht
    have ht0 : 0 < t := by linarith
    have : 2 * R / t ≤ 1 := by rw [div_le_one ht0]; exact ht
    simp only [c]
    rw [max_eq_left (by linarith)]
    exact min_eq_left (by linarith)
  have hcpos : ∀ t, R < t → 0 < c t := by
    intro t ht
    have ht0 : 0 < t := hR.trans ht
    have : 2 * R / t < 2 := by rw [div_lt_iff₀ ht0]; linarith
    simp only [c]
    rw [max_eq_left ht.le]
    exact lt_min one_pos (by linarith)
  have hcmono : ∀ t u, R < t → t < u → c t * t < c u * u := by
    intro t u ht hu
    have ht0 : 0 < t := hR.trans ht
    have hu0 : 0 < u := ht0.trans hu
    have a : c t * t = min t (2 * t - 2 * R) := by
      simp only [c]
      rw [max_eq_left ht.le, min_mul_of_nonneg _ _ ht0.le, one_mul]
      congr 1; field_simp
    have b : c u * u = min u (2 * u - 2 * R) := by
      simp only [c]
      rw [max_eq_left (ht.trans hu).le, min_mul_of_nonneg _ _ hu0.le, one_mul]
      congr 1; field_simp
    rw [a, b]
    exact lt_min (lt_of_le_of_lt (min_le_left _ _) hu) (lt_of_le_of_lt (min_le_right _ _) (by linarith))
  let ρ : E → E := fun x => c ‖x‖ • x
  have hρc : Continuous ρ := (hcc.comp continuous_norm).smul continuous_id
  have hρn : ∀ x, R < ‖x‖ → ‖ρ x‖ = c ‖x‖ * ‖x‖ := by
    intro x hx
    simp only [ρ, norm_smul, Real.norm_eq_abs, abs_of_pos (hcpos _ hx)]
  have hρ0 : ∀ x, ‖x‖ ≤ R → ρ x = 0 := fun x hx => by simp [ρ, hc0 _ hx]
  have hρne : ∀ x, R < ‖x‖ → ρ x ≠ 0 := by
    intro x hx h
    have := hρn x hx
    rw [h, norm_zero] at this
    have := mul_pos (hcpos _ hx) (hR.trans hx)
    linarith
  have hρinj : ∀ x y, R < ‖x‖ → R < ‖y‖ → ρ x = ρ y → x = y := by
    intro x y hx hy e
    have en : c ‖x‖ * ‖x‖ = c ‖y‖ * ‖y‖ := by rw [← hρn x hx, ← hρn y hy, e]
    have : ‖x‖ = ‖y‖ := by
      rcases lt_trichotomy ‖x‖ ‖y‖ with h | h | h
      · exact absurd en (hcmono _ _ hx h).ne
      · exact h
      · exact absurd en (hcmono _ _ hy h).ne'
    simp only [ρ, this] at e
    exact smul_right_injective E (hcpos _ hy).ne' e
  have hρs : Function.Surjective ρ := by
    intro y
    by_cases hy : y = 0
    · exact ⟨0, by simp [hy, ρ]⟩
    have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
    rcases le_total (2 * R) ‖y‖ with h | h
    · exact ⟨y, by simp [ρ, hc1 _ h]⟩
    · refine ⟨((‖y‖ + 2 * R) / (2 * ‖y‖)) • y, ?_⟩
      have en : ‖((‖y‖ + 2 * R) / (2 * ‖y‖)) • y‖ = (‖y‖ + 2 * R) / 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]; field_simp
      have h3 : R < (‖y‖ + 2 * R) / 2 := by linarith
      have h4 : c ((‖y‖ + 2 * R) / 2) = 2 * ‖y‖ / (‖y‖ + 2 * R) := by
        simp only [c]
        rw [max_eq_left h3.le, min_eq_right]
        · field_simp; ring
        · have : 1 ≤ 2 * R / ((‖y‖ + 2 * R) / 2) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
      simp only [ρ, en, h4, smul_smul]
      have : 2 * ‖y‖ / (‖y‖ + 2 * R) * ((‖y‖ + 2 * R) / (2 * ‖y‖)) = 1 := by field_simp
      rw [this, one_smul]
  have hco : ∀ (N : E → E) (r : ℝ), (∀ x, r ≤ ‖x‖ → N x = x) →
      Tendsto N (cocompact E) (cocompact E) := by
    intro N r hN
    refine tendsto_id.congr' ?_
    have : ∀ᶠ x : E in cocompact E, r ≤ ‖x‖ :=
      (tendsto_norm_cocompact_atTop (E := E)).eventually_ge_atTop r
    exact this.mono fun x hx => (hN x hx).symm
  obtain ⟨F, hF⟩ := exists_homeo_of_fibres Φ ρ c1 hρc c2 hρs (hco Φ _ c3)
    (hco ρ (2 * R) fun x hx => by simp [ρ, hc1 _ hx]) (by
      intro x y
      rcases le_or_gt ‖x‖ R with hx | hx <;> rcases le_or_gt ‖y‖ R with hy | hy
      · rw [c4 x hx, c4 y hy, hρ0 x hx, hρ0 y hy]; simp
      · rw [c4 x hx, hρ0 x hx]
        exact ⟨fun e => absurd e.symm (c6 y hy), fun e => absurd e.symm (hρne y hy)⟩
      · rw [c4 y hy, hρ0 y hy]
        exact ⟨fun e => absurd e (c6 x hx), fun e => absurd e (hρne x hx)⟩
      · exact ⟨fun e => by rw [c7 x y hx hy e], fun e => by rw [hρinj x y hx hy e]⟩)
  refine ⟨F, max (R + 1) (2 * R), by positivity, fun x hx => ?_, fun y => ?_⟩
  · have a : Φ x = x := c3 x ((le_max_left _ _).trans hx)
    have b : ρ x = x := by simp [ρ, hc1 _ ((le_max_right _ _).trans hx)]
    have := hF x
    rwa [a, b] at this
  · obtain ⟨x, rfl⟩ := c2 y
    rw [hF]
    rcases le_or_gt ‖x‖ R with hx | hx
    · rw [c4 x hx, hρ0 x hx]
      exact ⟨fun _ => hV.zero, fun _ => c5⟩
    · rw [← c8 x hx, hLV x hx.le]
      exact (hV.smul _ x (hcpos _ hx)).symm

end KnotLB

/-!
# Inversions

`inv Q x = (Q x)⁻¹ • x` for a function `Q` that behaves like a squared norm. Conjugating a homeomorphism
that fixes `0` by inversions gives a homeomorphism (`exists_conj`). An inversion centred at a point of a
circle turns the circle into a line. `exists_long` combines these facts.
-/

open Set Filter Topology

namespace KnotLB

/-- `Q` behaves like a squared norm. -/
structure IsQ (Q : E → ℝ) : Prop where
  cont : Continuous Q
  hom : ∀ (t : ℝ) x, Q (t • x) = t ^ 2 * Q x
  lower : ∀ x, ‖x‖ ^ 2 ≤ Q x
  upper : ∀ x, Q x ≤ 3 * ‖x‖ ^ 2

/-- Inversion with respect to `Q`. -/
noncomputable def inv (Q : E → ℝ) (x : E) : E := (Q x)⁻¹ • x

variable {Q Q₁ Q₂ : E → ℝ}

theorem IsQ.pos (h : IsQ Q) {x : E} (hx : x ≠ 0) : 0 < Q x :=
  lt_of_lt_of_le (by have := norm_pos_iff.2 hx; positivity) (h.lower x)

@[simp] theorem inv_zero' : inv Q 0 = 0 := by simp [inv]

theorem inv_ne_zero' (h : IsQ Q) {x : E} (hx : x ≠ 0) : inv Q x ≠ 0 :=
  smul_ne_zero (inv_ne_zero (h.pos hx).ne') hx

theorem inv_inv' (h : IsQ Q) (x : E) : inv Q (inv Q x) = x := by
  by_cases hx : x = 0
  · simp [hx]
  have := (h.pos hx).ne'
  simp only [inv, h.hom, smul_smul]
  have e : ((Q x)⁻¹ ^ 2 * Q x)⁻¹ * (Q x)⁻¹ = 1 := by field_simp
  rw [e, one_smul]

theorem continuousAt_inv (h : IsQ Q) {x : E} (hx : x ≠ 0) : ContinuousAt (inv Q) x :=
  (h.cont.continuousAt.inv₀ (h.pos hx).ne').smul continuousAt_id

theorem norm_inv_eq (h : IsQ Q) {x : E} (hx : x ≠ 0) : ‖inv Q x‖ = ‖x‖ / Q x := by
  rw [inv, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (h.pos hx)]
  field_simp

theorem norm_inv_le (h : IsQ Q) (x : E) : ‖inv Q x‖ ≤ ‖x‖⁻¹ := by
  by_cases hx : x = 0
  · simp [hx]
  have h0 := norm_pos_iff.2 hx
  rw [norm_inv_eq h hx, div_le_iff₀ (h.pos hx)]
  calc ‖x‖ = ‖x‖⁻¹ * ‖x‖ ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.lower x) (by positivity)

theorem le_norm_inv (h : IsQ Q) {x : E} (hx : x ≠ 0) : (3 * ‖x‖)⁻¹ ≤ ‖inv Q x‖ := by
  have h0 := norm_pos_iff.2 hx
  rw [norm_inv_eq h hx, le_div_iff₀ (h.pos hx)]
  calc (3 * ‖x‖)⁻¹ * Q x ≤ (3 * ‖x‖)⁻¹ * (3 * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h.upper x) (by positivity)
    _ = ‖x‖ := by field_simp

theorem tendsto_inv_zero (h : IsQ Q) : Tendsto (inv Q) (𝓝[≠] 0) (cocompact E) := by
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
  have h1 : Tendsto (fun x : E => 3 * ‖x‖) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun x : E => 3 * ‖x‖) (𝓝 0) (𝓝 (3 * ‖(0 : E)‖)) :=
        (continuous_const.mul continuous_norm).tendsto 0
      rw [norm_zero, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      have := norm_pos_iff.2 (show x ≠ 0 from hx)
      simp only [mem_Ioi]; positivity
  refine tendsto_atTop_mono' _ ?_ (tendsto_inv_nhdsGT_zero.comp h1)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact le_norm_inv h hx

theorem tendsto_inv_cocompact (h : IsQ Q) : Tendsto (inv Q) (cocompact E) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (norm_inv_le h) ?_
  exact tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := E))

theorem continuous_conj (h₁ : IsQ Q₁) (h₂ : IsQ Q₂) (g : E ≃ₜ E) (g0 : g 0 = 0) :
    Continuous fun x => inv Q₂ (g (inv Q₁ x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    rw [continuousAt_iff_punctured_nhds]
    simp only [inv_zero', g0]
    exact (tendsto_inv_cocompact h₂).comp
      (g.isClosedEmbedding.tendsto_cocompact.comp (tendsto_inv_zero h₁))
  · have h3 : g (inv Q₁ x) ≠ 0 := by
      intro e
      rw [← g0] at e
      exact inv_ne_zero' h₁ hx (g.injective e)
    exact ContinuousAt.comp (f := fun x => g (inv Q₁ x)) (continuousAt_inv h₂ h3)
      (g.continuous.continuousAt.comp (continuousAt_inv h₁ hx))

/-- Conjugating by inversions. -/
theorem exists_conj (h₁ : IsQ Q₁) (h₂ : IsQ Q₂) (g : E ≃ₜ E) (g0 : g 0 = 0) :
    ∃ H : E ≃ₜ E, ∀ x, H x = inv Q₂ (g (inv Q₁ x)) := by
  have g0' : g.symm 0 = 0 := by rw [Homeomorph.symm_apply_eq, g0]
  refine ⟨⟨⟨fun x => inv Q₂ (g (inv Q₁ x)), fun x => inv Q₁ (g.symm (inv Q₂ x)), fun x => ?_, fun x => ?_⟩,
    continuous_conj h₁ h₂ g g0, continuous_conj h₂ h₁ g.symm g0'⟩, fun x => rfl⟩
  · simp only [inv_inv' h₂, Homeomorph.symm_apply_apply, inv_inv' h₁]
  · simp only [inv_inv' h₁, Homeomorph.apply_symm_apply, inv_inv' h₂]

/-- The square of the maximum norm. -/
noncomputable def Qs (x : E) : ℝ := ‖x‖ ^ 2

/-- The Euclidean square. -/
def Qe (x : E) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

theorem isQ_Qs : IsQ Qs where
  cont := by unfold Qs; fun_prop
  hom t x := by simp only [Qs, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  lower x := le_rfl
  upper x := by unfold Qs; nlinarith [sq_nonneg ‖x‖]

theorem isQ_Qe : IsQ Qe where
  cont := by unfold Qe; fun_prop
  hom t x := by simp only [Qe, Pi.smul_apply, smul_eq_mul]; ring
  lower x := by
    have h0 : 0 ≤ Qe x := by unfold Qe; positivity
    have : ‖x‖ ≤ Real.sqrt (Qe x) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs]
      apply Real.abs_le_sqrt
      have a0 := sq_nonneg (x 0)
      have a1 := sq_nonneg (x 1)
      have a2 := sq_nonneg (x 2)
      unfold Qe
      fin_cases i
      · change x 0 ^ 2 ≤ _; linarith
      · change x 1 ^ 2 ≤ _; linarith
      · change x 2 ^ 2 ≤ _; linarith
    calc ‖x‖ ^ 2 ≤ Real.sqrt (Qe x) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) this 2
      _ = Qe x := Real.sq_sqrt h0
  upper x := by
    have h : ∀ i, x i ^ 2 ≤ ‖x‖ ^ 2 := fun i => by
      rw [← sq_abs (x i), ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
    unfold Qe
    linarith [h 0, h 1, h 2]

/-- The unit circle in the plane `x₂ = 0`. -/
def Circ : Set E := {x | x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1}

/-- The bent line `x₀ = -|x₁|` in the plane `x₂ = 0`. -/
def Vee : Set E := {x | x 2 = 0 ∧ x 0 = -|x 1|}

theorem circle_line {s : E} (hs : s ∈ Circ) (z : E) :
    (z ≠ 0 ∧ inv Qe z + s ∈ Circ) ↔ (z 2 = 0 ∧ z 0 * s 0 + z 1 * s 1 = -1 / 2) := by
  obtain ⟨hs2, hs1⟩ := hs
  have key : z ≠ 0 → (inv Qe z + s ∈ Circ ↔ (z 2 = 0 ∧ z 0 * s 0 + z 1 * s 1 = -1 / 2)) := by
    intro hz
    have hq := isQ_Qe.pos hz
    simp only [Circ, inv, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs2, add_zero]
    constructor
    · rintro ⟨h2, h1⟩
      have hz2 : z 2 = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h (inv_ne_zero hq.ne')
        · exact h
      refine ⟨hz2, ?_⟩
      have hQ : Qe z = z 0 ^ 2 + z 1 ^ 2 := by simp [Qe, hz2]
      have e : (Qe z)⁻¹ * (1 + 2 * (z 0 * s 0 + z 1 * s 1)) = 0 := by
        have e1 : (Qe z)⁻¹ ^ 2 * (z 0 ^ 2 + z 1 ^ 2) = (Qe z)⁻¹ := by
          rw [← hQ]; field_simp
        linear_combination h1 - hs1 - e1
      rcases mul_eq_zero.1 e with h | h
      · exact absurd h (inv_ne_zero hq.ne')
      · linarith
    · rintro ⟨hz2, h1⟩
      refine ⟨by simp [hz2], ?_⟩
      have hQ : Qe z = z 0 ^ 2 + z 1 ^ 2 := by simp [Qe, hz2]
      have e1 : (Qe z)⁻¹ ^ 2 * (z 0 ^ 2 + z 1 ^ 2) = (Qe z)⁻¹ := by
        rw [← hQ]; field_simp
      linear_combination e1 + hs1 + 2 * (Qe z)⁻¹ * h1
  constructor
  · rintro ⟨hz, h⟩; exact (key hz).1 h
  · rintro h
    have hz : z ≠ 0 := by
      rintro rfl
      have := h.2
      norm_num at this
    exact ⟨hz, (key hz).2 h⟩

/-- The line obtained from a circle, moved to `Vee`. -/
theorem exists_line_vee {s : E} (hs : s ∈ Circ) :
    ∃ H : E ≃ₜ E, ∀ z, (z 2 = 0 ∧ z 0 * s 0 + z 1 * s 1 = -1 / 2) ↔ H z ∈ Vee := by
  obtain ⟨-, hs1⟩ := hs
  refine ⟨⟨⟨fun z => ![z 0 * s 0 + z 1 * s 1 + 1 / 2 - |z 1 * s 0 - z 0 * s 1|, z 1 * s 0 - z 0 * s 1, z 2],
    fun y => ![(y 0 - 1 / 2 + |y 1|) * s 0 - y 1 * s 1, (y 0 - 1 / 2 + |y 1|) * s 1 + y 1 * s 0, y 2],
    ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro z
    ext i
    fin_cases i
    · simp; linear_combination (z 0) * hs1
    · simp; linear_combination (z 1) * hs1
    · simp
  · intro y
    have e : ((y 0 - 1 / 2 + |y 1|) * s 1 + y 1 * s 0) * s 0 -
        ((y 0 - 1 / 2 + |y 1|) * s 0 - y 1 * s 1) * s 1 = y 1 := by linear_combination (y 1) * hs1
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [e]
      linear_combination (y 0 - 1 / 2 + |y 1|) * hs1
    · simpa using e
    · simp
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · intro z
    change _ ↔ (z 2 = 0 ∧ z 0 * s 0 + z 1 * s 1 + 1 / 2 - |z 1 * s 0 - z 0 * s 1| =
      -|z 1 * s 0 - z 0 * s 1|)
    constructor
    · rintro ⟨h2, h⟩; exact ⟨h2, by linarith⟩
    · rintro ⟨h2, h⟩; exact ⟨h2, by linarith⟩

/-- If a homeomorphism takes `A ∋ 0` to the unit circle, then another one takes the inverted set to
the bent line. -/
theorem exists_long {A : Set E} (g : E ≃ₜ E) (hg : ∀ x, x ∈ A ↔ g x ∈ Circ) (h0 : (0 : E) ∈ A) :
    ∃ k : E ≃ₜ E, ∀ z, (z ≠ 0 ∧ inv Qs z ∈ A) ↔ k z ∈ Vee := by
  have hs : g 0 ∈ Circ := (hg 0).1 h0
  obtain ⟨H, hH⟩ := exists_conj isQ_Qs isQ_Qe (g.trans (Homeomorph.addRight (-g 0))) (by simp)
  obtain ⟨K, hK⟩ := exists_line_vee hs
  refine ⟨H.trans K, fun z => ?_⟩
  rw [Homeomorph.trans_apply, ← hK, ← circle_line hs]
  have e : inv Qe (H z) + g 0 = g (inv Qs z) := by
    rw [hH, inv_inv' isQ_Qe]
    simp
  rw [e, ← hg]
  have H0 : H 0 = 0 := by rw [hH]; simp
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨fun e => hz (H.injective (e.trans H0.symm)), h⟩
  · rintro ⟨hz, h⟩
    exact ⟨fun e => hz (by rw [e, H0]), h⟩

end KnotLB

/-!
# Squeezing the upper half space towards the origin

A homeomorphism of the form `x ↦ c (x₀) • x` that fixes the half space `x₀ ≤ -1/2` pointwise and moves a
given bounded subset of `x₀ ≥ -1/4` close to the origin.
-/

open Set Filter Topology

namespace KnotLB

private lemma com_den {l t : ℝ} (hl : 0 < l) : 0 < 1 + 2 * (1 - l) * max (-1 / 2) (min t 0) := by
  have h1 : -1 / 2 ≤ max (-1 / 2) (min t 0) := le_max_left _ _
  have h2 : max (-1 / 2) (min t 0) ≤ 0 := max_le (by norm_num) (min_le_right _ _)
  rcases h2.eq_or_lt with h | h
  · rw [h]; norm_num
  · nlinarith

private lemma com_inv {l t : ℝ} (hl : 0 < l) :
    l⁻¹ / (1 + 2 * (1 - l⁻¹) * max (-1 / 2)
      (min (l / (1 + 2 * (1 - l) * max (-1 / 2) (min t 0)) * t) 0)) *
      (l / (1 + 2 * (1 - l) * max (-1 / 2) (min t 0))) = 1 := by
  rcases le_total 0 t with h | h
  · have e : max (-1 / 2 : ℝ) (min t 0) = 0 := by rw [min_eq_right h]; norm_num
    rw [e, mul_zero, add_zero, div_one]
    have e' : max (-1 / 2 : ℝ) (min (l * t) 0) = 0 := by
      rw [min_eq_right (by positivity)]; norm_num
    rw [e', mul_zero, add_zero, div_one, inv_mul_cancel₀ hl.ne']
  · rw [min_eq_left h]
    rcases le_total t (-1 / 2) with h' | h'
    · have e : l / (1 + 2 * (1 - l) * max (-1 / 2) t) = 1 := by
        rw [max_eq_left h']
        have : 1 + 2 * (1 - l) * (-1 / 2) = l := by ring
        rw [this, div_self hl.ne']
      rw [e, one_mul, min_eq_left h, max_eq_left h', mul_one]
      have : 1 + 2 * (1 - l⁻¹) * (-1 / 2) = l⁻¹ := by ring
      rw [this, div_self (by positivity)]
    · have hq := com_den (t := t) hl
      rw [min_eq_left h, max_eq_right h'] at hq
      rw [max_eq_right h']
      have hu0 : l / (1 + 2 * (1 - l) * t) * t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      have hu1 : -1 / 2 ≤ l / (1 + 2 * (1 - l) * t) * t := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hq]
        nlinarith
      rw [min_eq_left hu0, max_eq_right hu1]
      have e : 1 + 2 * (1 - l⁻¹) * (l / (1 + 2 * (1 - l) * t) * t) = 1 / (1 + 2 * (1 - l) * t) := by
        rw [eq_div_iff hq.ne']
        field_simp
        ring
      rw [e]
      field_simp

theorem exists_compress {K : Set E} {B ε : ℝ} (hB : ∀ x ∈ K, ‖x‖ ≤ B) (hK : ∀ x ∈ K, -1 / 4 ≤ x 0)
    (hε : 0 < ε) :
    ∃ C : E ≃ₜ E, (∀ x, ∃ c : ℝ, 0 < c ∧ C x = c • x) ∧ (∀ x, x 0 ≤ -1 / 2 → C x = x) ∧
      (∀ x, -1 / 2 ≤ C x 0 ↔ -1 / 2 ≤ x 0) ∧ ∀ x ∈ K, ‖C x‖ < ε := by
  set l : ℝ := min 1 (ε / (4 * (|B| + 1))) with hl
  have hB0 : 0 < |B| + 1 := by positivity
  have hl0 : 0 < l := lt_min one_pos (by positivity)
  have hl1 : l ≤ 1 := min_le_left _ _
  have hl2 : l * (4 * (|B| + 1)) ≤ ε := by
    have : l ≤ ε / (4 * (|B| + 1)) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  have hcont : ∀ l : ℝ, 0 < l →
      Continuous fun x : E => l / (1 + 2 * (1 - l) * max (-1 / 2) (min (x 0) 0)) := fun l hl => by
    refine continuous_const.div (by fun_prop) fun x => (com_den hl).ne'
  have hpos : ∀ l : ℝ, 0 < l → ∀ x : E,
      0 < l / (1 + 2 * (1 - l) * max (-1 / 2) (min (x 0) 0)) := fun l hl x => div_pos hl (com_den hl)
  obtain ⟨C, hC, -⟩ := exists_scale (fun x => x 0) (fun s x _ => by simp)
    (fun t => l / (1 + 2 * (1 - l) * max (-1 / 2) (min t 0)))
    (fun t => l⁻¹ / (1 + 2 * (1 - l⁻¹) * max (-1 / 2) (min t 0)))
    (hcont l hl0) (hcont l⁻¹ (inv_pos.2 hl0)) (hpos l hl0) (hpos l⁻¹ (inv_pos.2 hl0))
    (fun x => com_inv hl0)
    (fun x => by have := com_inv (t := x 0) (inv_pos.2 hl0); rwa [inv_inv] at this)
  have hfix : ∀ x : E, x 0 ≤ -1 / 2 → C x = x := by
    intro x hx
    rw [hC, min_eq_left (by linarith), max_eq_left hx]
    have : 1 + 2 * (1 - l) * (-1 / 2) = l := by ring
    rw [this, div_self hl0.ne', one_smul]
  refine ⟨C, fun x => ⟨_, hpos l hl0 x, hC x⟩, hfix, fun x => ?_, fun x hx => ?_⟩
  · constructor
    · intro h
      by_contra hcon
      push Not at hcon
      rw [hfix x hcon.le] at h
      linarith
    · intro h
      rw [hC, Pi.smul_apply, smul_eq_mul]
      rcases le_total 0 (x 0) with h0 | h0
      · have := mul_nonneg (hpos l hl0 x).le h0
        linarith
      · have hq := com_den (t := x 0) hl0
        rw [min_eq_left h0, max_eq_right h] at hq ⊢
        rw [div_mul_eq_mul_div, le_div_iff₀ hq]
        nlinarith
  · have hm : -1 / 4 ≤ max (-1 / 2) (min (x 0) 0) :=
      le_max_of_le_right (le_min (hK x hx) (by norm_num))
    have hd : 1 / 2 ≤ 1 + 2 * (1 - l) * max (-1 / 2) (min (x 0) 0) := by nlinarith
    have hc : l / (1 + 2 * (1 - l) * max (-1 / 2) (min (x 0) 0)) ≤ 2 * l := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    rw [hC, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos l hl0 x)]
    have h1 : ‖x‖ ≤ |B| := (hB x hx).trans (le_abs_self B)
    calc _ ≤ 2 * l * |B| := mul_le_mul hc h1 (norm_nonneg x) (by positivity)
      _ < ε := by nlinarith

end KnotLB

/-!
# The local picture around the joining edge

Coordinates: `x₀` is vertical and the origin is the apex of the tent. The top edge of the unknotted
polygon is `eb`, at height `-1/2`; everything else of that polygon is a set `W` below height `-1/2`.
-/

open Set Filter Topology
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

/-- The top edge of the unknotted polygon. -/
def eb : Set E := {x | x 2 = 0 ∧ x 0 = -1 / 2 ∧ |x 1| ≤ 1 / 2}
/-- The tent over that edge, with apex `0`. -/
def tent : Set E := {x | x 2 = 0 ∧ x 0 = -|x 1| ∧ |x 1| ≤ 1 / 2}
/-- The two connecting edges. -/
def legs : Set E := {x | x 2 = 0 ∧ |x 1| = 1 / 2 ∧ |x 0| ≤ 1 / 2}
/-- The bottom edge of the second polygon. -/
def et : Set E := {x | x 2 = 0 ∧ x 0 = 1 / 2 ∧ |x 1| ≤ 1 / 2}

/-- Vertical unit vector. -/
def e0 : E := ![1, 0, 0]
/-- Unit vector along the joining edge. -/
def e1 : E := ![0, 1, 0]

@[simp] theorem e0_0 : e0 0 = 1 := rfl
@[simp] theorem e0_1 : e0 1 = 0 := rfl
@[simp] theorem e0_2 : e0 2 = 0 := rfl
@[simp] theorem e1_0 : e1 0 = 0 := rfl
@[simp] theorem e1_1 : e1 1 = 1 := rfl
@[simp] theorem e1_2 : e1 2 = 0 := rfl

theorem norm_eq3 (z : E) : ‖z‖ = max (max |z 0| |z 1|) |z 2| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs]
  · exact max_le (max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)) (norm_le_pi_norm z 2)

theorem ext3 {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Raising the top edge to the tent. -/
theorem exists_tent {W : Set E}
    (hWe : ∀ x ∈ W, |x 1| < 1 / 2 → |x 2| < 1 → x 0 ≤ -3 / 2) :
    ∃ T : E ≃ₜ E, ∀ x, x ∈ W ∪ eb ↔ T x ∈ W ∪ tent := by
  let f : E → ℝ := fun x => max 0 (1 / 2 - |x 1| - |x 2| - max 0 (-1 / 2 - x 0))
  have hf : Continuous f := by fun_prop
  obtain ⟨T, hT⟩ := exists_shear e0 f hf (C := 1 / 2) (κ := 0)
    (fun x => by
      have h1 := abs_nonneg (x 1)
      have h2 := abs_nonneg (x 2)
      have h3 : (0 : ℝ) ≤ max 0 (-1 / 2 - x 0) := le_max_left _ _
      have h4 : (0 : ℝ) ≤ f x := le_max_left _ _
      rw [abs_of_nonneg h4]
      exact max_le (by norm_num) (by linarith))
    (by norm_num)
    (fun x t ht => by
      simp only [f, zero_mul, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0_0, e0_1, e0_2,
        mul_one, mul_zero, add_zero]
      apply max_le_max le_rfl
      have : max 0 (-1 / 2 - (x 0 + t)) ≤ max 0 (-1 / 2 - x 0) := max_le_max le_rfl (by linarith)
      linarith)
  have hfW : ∀ x ∈ W, T x = x := by
    intro x hx
    have h2 := abs_nonneg (x 2)
    have h3 : (0 : ℝ) ≤ max 0 (-1 / 2 - x 0) := le_max_left _ _
    have : f x = 0 := by
      apply max_eq_left
      by_cases h1 : |x 1| < 1 / 2
      · by_cases h4 : |x 2| < 1
        · have h5 := hWe x hx h1 h4
          have h6 : -1 / 2 - x 0 ≤ max 0 (-1 / 2 - x 0) := le_max_right _ _
          have := abs_nonneg (x 1)
          linarith
        · have := abs_nonneg (x 1)
          linarith
      · linarith
    rw [hT, this, zero_smul, add_zero]
  have hfe : ∀ x ∈ eb, T x 2 = 0 ∧ T x 0 = -|x 1| ∧ T x 1 = x 1 := by
    rintro x ⟨h2, h0, h1⟩
    have : f x = 1 / 2 - |x 1| := by
      simp only [f, h2, h0, abs_zero, sub_self, max_self, sub_zero]
      exact max_eq_right (by linarith)
    rw [hT, this]
    refine ⟨by simp [h2], ?_, by simp⟩
    simp [h0]; ring
  refine ⟨T, fun x => ⟨?_, ?_⟩⟩
  · rintro (h | h)
    · left; rwa [hfW x h]
    · right
      obtain ⟨a, b, c⟩ := hfe x h
      exact ⟨a, by rw [c]; exact b, by rw [c]; exact h.2.2⟩
  · rintro (h | h)
    · left
      have := hfW _ h
      rwa [T.injective this] at h
    · right
      let y : E := ![-1 / 2, T x 1, 0]
      have hy : y ∈ eb := ⟨rfl, rfl, h.2.2⟩
      obtain ⟨a, b, c⟩ := hfe y hy
      have : T y = T x := ext3 (by rw [b, h.2.1]; rfl) c (by rw [a, h.1])
      rwa [T.injective this] at hy

theorem cone_vee : Cone Vee where
  zero := by simp [Vee]
  smul t x ht := by
    simp only [Vee, mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
    constructor
    · rintro ⟨h2, h0⟩
      refine ⟨by simpa [ht.ne'] using h2, ?_⟩
      have : t * (x 0 + |x 1|) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h ht.ne'
      · linarith
    · rintro ⟨h2, h0⟩
      exact ⟨by simp [h2], by rw [h0]; ring⟩

theorem isClosed_vee : IsClosed Vee := by
  have : Vee = {x : E | x 2 = 0} ∩ {x : E | x 0 = -|x 1|} := rfl
  rw [this]
  exact (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop))

theorem mem_tent_iff {x : E} : x ∈ tent ↔ x ∈ Vee ∧ -1 / 2 ≤ x 0 := by
  simp only [tent, Vee, mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, by linarith⟩
  · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, by linarith⟩

theorem zero_mem_tent : (0 : E) ∈ tent := by simp [tent]

/-- The inverted set. -/
def Inv (A : Set E) : Set E := {z | z ≠ 0 ∧ inv Qs z ∈ A}

/-- Straightening of the inverted set. -/
theorem exists_F {A : Set E} (ht : tent ⊆ A) (hA : ∀ x ∈ A, x ∈ tent ∨ x 0 ≤ -1 / 2)
    (k : E ≃ₜ E) (hk : ∀ z, z ∈ Inv A ↔ k z ∈ Vee) :
    (∃ (F : E ≃ₜ E) (R : ℝ), 0 < R ∧ (∀ z, R ≤ ‖z‖ → F z = z) ∧ ∀ z, z ∈ Inv A ↔ F z ∈ Vee) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Inv A, z 0 < 0 ∧ δ ≤ ‖z‖ := by
  have hcl : IsClosed (Inv A) := by
    have : Inv A = k ⁻¹' Vee := by ext z; exact hk z
    rw [this]
    exact isClosed_vee.preimage k.continuous
  refine ⟨exists_straighten cone_vee hcl (R := 3) (by norm_num) (fun z hz => ?_) k hk, ?_⟩
  · have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
    have hq : 0 < (Qs z)⁻¹ := inv_pos.2 (isQ_Qs.pos hz0)
    have hn : ‖inv Qs z‖ ≤ 1 / 3 := by
      refine (norm_inv_le isQ_Qs z).trans ?_
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hc0 : |inv Qs z 0| ≤ 1 / 3 := (norm_le_pi_norm (inv Qs z) 0).trans hn
    have hvee : inv Qs z ∈ Vee ↔ z ∈ Vee := cone_vee.smul _ z hq
    have hlow := (abs_le.1 hc0).1
    constructor
    · rintro ⟨-, h⟩
      rcases hA _ h with h | h
      · exact hvee.1 (mem_tent_iff.1 h).1
      · linarith
    · intro h
      exact ⟨hz0, ht (mem_tent_iff.2 ⟨hvee.2 h, by linarith⟩)⟩
  · have h0 : (0 : E) ∉ Inv A := fun h => h.1 rfl
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl 0 h0
    refine ⟨δ, hδ, fun z hz => ⟨?_, ?_⟩⟩
    · have hq : 0 < (Qs z)⁻¹ := inv_pos.2 (isQ_Qs.pos hz.1)
      have key : inv Qs z 0 < 0 := by
        rcases hA _ hz.2 with h | h
        · obtain ⟨h2, h0, -⟩ := h
          rcases (abs_nonneg (inv Qs z 1)).eq_or_lt with h1 | h1
          · exfalso
            have h1' : inv Qs z 1 = 0 := abs_eq_zero.1 h1.symm
            refine inv_ne_zero' isQ_Qs hz.1 (ext3 ?_ h1' h2)
            rw [h0, h1']; simp
          · linarith
        · linarith
      have : (Qs z)⁻¹ * z 0 < 0 := key
      by_contra hcon
      push Not at hcon
      have := mul_nonneg hq.le hcon
      linarith
    · by_contra hcon
      push Not at hcon
      exact hball (by simpa using hcon) hz

/-- The inverted triangle `eb ∪ tent` is the graph of `t ↦ -max |t| 2`. -/
theorem mem_inv_triangle (z : E) : z ∈ Inv (eb ∪ tent) ↔ z 2 = 0 ∧ z 0 = -max |z 1| 2 := by
  constructor
  · rintro ⟨hz, h⟩
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have hq : 0 < ‖z‖ ^ 2 := by positivity
    have e : ∀ i, inv Qs z i = z i / ‖z‖ ^ 2 := fun i => by
      simp only [inv, Qs, Pi.smul_apply, smul_eq_mul]; field_simp
    rcases h with ⟨h2, h0, h1⟩ | ⟨h2, h0, h1⟩
    · rw [e] at h2 h0
      rw [e, abs_div, abs_of_pos hq] at h1
      have z2 : z 2 = 0 := by simpa [hq.ne'] using h2
      rw [div_eq_iff hq.ne'] at h0
      rw [div_le_iff₀ hq] at h1
      have a0 : |z 0| = 1 / 2 * ‖z‖ ^ 2 := by rw [h0, abs_mul, abs_of_pos hq]; norm_num
      have en : ‖z‖ = |z 0| := by
        conv_lhs => rw [norm_eq3]
        rw [z2, abs_zero, max_eq_left (by positivity), max_eq_left (by linarith)]
      have e2 : ‖z‖ = 2 := by
        rw [a0] at en
        have : ‖z‖ * (‖z‖ - 2) = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h hn.ne'
        · linarith
      rw [e2] at h0 h1
      refine ⟨z2, ?_⟩
      rw [max_eq_right (by linarith)]
      linarith
    · rw [e] at h2
      rw [e, e, abs_div, abs_of_pos hq] at h0
      rw [e, abs_div, abs_of_pos hq] at h1
      have z2 : z 2 = 0 := by simpa [hq.ne'] using h2
      have z0 : z 0 = -|z 1| := by field_simp at h0; exact h0
      have en : ‖z‖ = |z 1| := by
        rw [norm_eq3, z2, z0, abs_neg, abs_abs, max_self, abs_zero, max_eq_left (abs_nonneg _)]
      refine ⟨z2, ?_⟩
      rw [← en] at h1 z0 ⊢
      rw [div_le_iff₀ hq] at h1
      have : 2 ≤ ‖z‖ := by nlinarith
      rw [max_eq_left this, z0]
  · rintro ⟨z2, z0⟩
    have hz : z ≠ 0 := by
      rintro rfl
      have : (2 : ℝ) ≤ max |(0 : E) 1| 2 := le_max_right _ _
      simp at z0
    have en : ‖z‖ = max |z 1| 2 := by
      rw [norm_eq3, z2, z0, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ max |z 1| 2), abs_zero,
        max_eq_left (le_max_left _ _), max_eq_left (by positivity)]
    have e : ∀ i, inv Qs z i = z i / ‖z‖ ^ 2 := fun i => by
      simp only [inv, Qs, Pi.smul_apply, smul_eq_mul]; field_simp
    refine ⟨hz, ?_⟩
    rcases le_total |z 1| 2 with h | h
    · rw [max_eq_right h] at en z0
      left
      refine ⟨by rw [e, z2, zero_div], ?_, ?_⟩
      · rw [e, en, z0]; norm_num
      · rw [e, en, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 2), div_le_iff₀ (by norm_num)]
        linarith
    · rw [max_eq_left h] at en z0
      have h0 : 0 < |z 1| := by linarith
      right
      refine ⟨by rw [e, z2, zero_div], ?_, ?_⟩
      · rw [e, e, en, z0, abs_div, abs_of_pos (by positivity : 0 < |z 1| ^ 2), neg_div]
      · rw [e, en, abs_div, abs_of_pos (by positivity : 0 < |z 1| ^ 2), div_le_iff₀ (by positivity)]
        nlinarith

theorem exists_k0 : ∃ k : E ≃ₜ E, ∀ z, z ∈ Inv (eb ∪ tent) ↔ k z ∈ Vee := by
  refine ⟨⟨⟨fun z => ![z 0 + max |z 1| 2 - |z 1|, z 1, z 2],
    fun z => ![z 0 - max |z 1| 2 + |z 1|, z 1, z 2], ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro z; ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  · intro z; ext i; fin_cases i
    · simp; ring
    · simp
    · simp
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · refine continuous_pi fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  · intro z
    rw [mem_inv_triangle]
    change _ ↔ (z 2 = 0 ∧ z 0 + max |z 1| 2 - |z 1| = -|z 1|)
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, by linarith⟩
    · rintro ⟨a, b⟩; exact ⟨a, by linarith⟩

end KnotLB

/-!
# The local theorem

`core`: if `W ∪ eb` can be taken to a circle by a homeomorphism of space, then `W ∪ legs ∪ Y` is ambient
isotopic to `eb ∪ legs ∪ Y`. `undo`: the bump `eb ∪ legs` can be pushed back to the edge `et`.
-/

open Set Filter Topology
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

theorem fix_iff (H : E ≃ₜ E) {S : Set E} (h : ∀ x ∈ S, H x = x) (x : E) : x ∈ S ↔ H x ∈ S := by
  constructor
  · intro hx; rwa [h x hx]
  · intro hx
    have := H.injective (h _ hx)
    rwa [this] at hx

/-- A homeomorphism between the inverted sets that fixes `0` and is the identity far out. -/
theorem exists_F0 {W : Set E} (hW0 : ∀ x ∈ W, x 0 ≤ -1 / 2) (k : E ≃ₜ E)
    (hk : ∀ z, z ∈ Inv (W ∪ tent) ↔ k z ∈ Vee) :
    ∃ (F : E ≃ₜ E) (R : ℝ), 0 < R ∧ F 0 = 0 ∧ (∀ z, R ≤ ‖z‖ → F z = z) ∧
      ∀ z, z ∈ Inv (W ∪ tent) ↔ F z ∈ Inv (eb ∪ tent) := by
  obtain ⟨⟨F₁, R₁, hR₁, h₁, h₁'⟩, δ₁, hδ₁, hd₁⟩ := exists_F (A := W ∪ tent) subset_union_right
    (fun x hx => hx.elim (fun h => Or.inr (hW0 x h)) Or.inl) k hk
  obtain ⟨k₀, hk₀⟩ := exists_k0
  obtain ⟨⟨F₂, R₂, hR₂, h₂, h₂'⟩, δ₂, hδ₂, hd₂⟩ := exists_F (A := eb ∪ tent) subset_union_right
    (fun x hx => hx.elim (fun h => Or.inr h.2.1.le) Or.inl) k₀ hk₀
  set R : ℝ := max R₁ R₂ with hR
  have hR0 : 0 < R := lt_max_of_lt_left hR₁
  set δ : ℝ := min δ₁ δ₂ with hδ
  have hδ0 : 0 < δ := lt_min hδ₁ hδ₂
  set T : ℝ := R + 1 with hT
  let a : E → ℝ := fun z => max 0 (1 - (|z 1| + |z 2|) / δ)
  let b : E → ℝ := fun z => min 1 (max 0 ((z 0 + δ) / δ))
  have ha0 : ∀ z, 0 ≤ a z := fun z => le_max_left _ _
  have ha1 : ∀ z, a z ≤ 1 := fun z => max_le zero_le_one (by
    have : 0 ≤ (|z 1| + |z 2|) / δ := by positivity
    linarith)
  have hb0 : ∀ z, 0 ≤ b z := fun z => le_min zero_le_one (le_max_left _ _)
  have hb1 : ∀ z, b z ≤ 1 := fun z => min_le_left _ _
  have hab : ∀ z, 0 ≤ T * (a z * b z) ∧ T * (a z * b z) ≤ T := fun z => by
    have h1 : 0 ≤ a z * b z := mul_nonneg (ha0 z) (hb0 z)
    have h2 : a z * b z ≤ 1 := mul_le_one₀ (ha1 z) (hb0 z) (hb1 z)
    constructor
    · positivity
    · nlinarith
  obtain ⟨B, hB⟩ := exists_shear e0 (fun z => T * (a z * b z)) (by fun_prop) (C := T) (κ := 0)
    (fun z => by rw [abs_of_nonneg (hab z).1]; exact (hab z).2) (by norm_num)
    (fun z t ht => by
      have e1 : a (z + t • e0) = a z := by simp [a]
      have e2 : b z ≤ b (z + t • e0) := by
        simp only [b, Pi.add_apply, Pi.smul_apply, e0_0, smul_eq_mul, mul_one]
        refine min_le_min le_rfl (max_le_max le_rfl ?_)
        rw [div_le_div_iff_of_pos_right hδ0]
        linarith
      rw [e1, zero_mul, sub_zero]
      have := mul_le_mul_of_nonneg_left e2 (ha0 z)
      have hT0 : 0 < T := by linarith
      nlinarith)
  have hBfix : ∀ z : E, z 0 < 0 → δ ≤ ‖z‖ → B z = z := by
    intro z hz hn
    have : a z * b z = 0 := by
      by_cases h : |z 1| + |z 2| < δ
      · have h1 := abs_nonneg (z 1)
        have h2 := abs_nonneg (z 2)
        have h3 : δ ≤ |z 0| := by
          rw [norm_eq3] at hn
          rcases le_max_iff.1 hn with h | h
          · rcases le_max_iff.1 h with h | h
            · exact h
            · linarith
          · linarith
        rw [abs_of_neg hz] at h3
        have : b z = 0 := by
          simp only [b]
          have h4 : (z 0 + δ) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
          rw [max_eq_left h4]; norm_num
        rw [this, mul_zero]
      · push Not at h
        have : a z = 0 := by
          simp only [a]
          apply max_eq_left
          have : 1 ≤ (|z 1| + |z 2|) / δ := by rwa [le_div_iff₀ hδ0, one_mul]
          linarith
        rw [this, zero_mul]
    rw [hB, this, mul_zero, zero_smul, add_zero]
  have hB0 : B 0 = T • e0 := by
    have : a 0 * b 0 = 1 := by simp [a, b, hδ0.ne']
    rw [hB, this, mul_one, zero_add]
  have hT0 : 0 < T := by linarith
  have hnT : ‖T • e0‖ = T := by
    rw [norm_eq3]; simp [abs_of_pos hT0, hT0.le]
  have hF : ∀ z, R ≤ ‖z‖ → F₂.symm (F₁ z) = z := by
    intro z hz
    rw [h₁ z ((le_max_left _ _).trans hz), Homeomorph.symm_apply_eq, h₂ z ((le_max_right _ _).trans hz)]
  have hB1 : ∀ z, z ∈ Inv (W ∪ tent) ↔ B z ∈ Inv (W ∪ tent) := fix_iff B fun z hz =>
    hBfix z (hd₁ z hz).1 ((min_le_left _ _).trans (hd₁ z hz).2)
  have hB2 : ∀ z, z ∈ Inv (eb ∪ tent) ↔ B z ∈ Inv (eb ∪ tent) := fix_iff B fun z hz =>
    hBfix z (hd₂ z hz).1 ((min_le_right _ _).trans (hd₂ z hz).2)
  refine ⟨B.trans ((F₁.trans F₂.symm).trans B.symm), R + T, by linarith, ?_, ?_, ?_⟩
  · simp only [Homeomorph.trans_apply]
    rw [hB0, hF _ (by rw [hnT]; linarith), ← hB0, Homeomorph.symm_apply_apply]
  · intro z hz
    simp only [Homeomorph.trans_apply]
    rw [hF, Homeomorph.symm_apply_apply]
    have h1 : ‖B z - z‖ ≤ T := by
      rw [hB, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hab z).1]
      have : ‖e0‖ = 1 := by rw [norm_eq3]; simp
      rw [this, mul_one]; exact (hab z).2
    have h2 : ‖z‖ ≤ ‖B z‖ + ‖B z - z‖ := by
      calc ‖z‖ = ‖B z - (B z - z)‖ := by simp
        _ ≤ _ := norm_sub_le _ _
    linarith
  · intro z
    simp only [Homeomorph.trans_apply]
    rw [hB1, h₁', hB2 (B.symm _), Homeomorph.apply_symm_apply, h₂', Homeomorph.apply_symm_apply]

theorem exists_G {W : Set E} (hW0 : ∀ x ∈ W, x 0 ≤ -1 / 2) (k : E ≃ₜ E)
    (hk : ∀ z, z ∈ Inv (W ∪ tent) ↔ k z ∈ Vee) :
    ∃ G : E ≃ₜ E, (∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖x‖ < ε → G x = x) ∧
      ∀ x, x ∈ W ∪ tent ↔ G x ∈ eb ∪ tent := by
  obtain ⟨F, R, hR, F0, hFR, hF⟩ := exists_F0 hW0 k hk
  obtain ⟨G, hG⟩ := exists_conj isQ_Qs isQ_Qs F F0
  have G0 : G 0 = 0 := by rw [hG]; simp [F0]
  refine ⟨G, ⟨R⁻¹, inv_pos.2 hR, fun x hx => ?_⟩, fun x => ?_⟩
  · by_cases h : x = 0
    · rw [h, G0]
    · have hn := norm_pos_iff.2 h
      rw [hG, hFR, inv_inv' isQ_Qs]
      rw [norm_inv_eq isQ_Qs h, Qs, le_div_iff₀ (by positivity)]
      have : R * ‖x‖ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hx.le hR.le
        rwa [mul_inv_cancel₀ hR.ne'] at this
      nlinarith
  · by_cases h : x = 0
    · rw [h, G0]
      exact ⟨fun _ => Or.inr zero_mem_tent, fun _ => Or.inr zero_mem_tent⟩
    · have hz := inv_ne_zero' isQ_Qs h
      have h1 : x ∈ W ∪ tent ↔ inv Qs x ∈ Inv (W ∪ tent) := by
        simp only [Inv, mem_ofPred_eq, inv_inv' isQ_Qs]
        exact ⟨fun h => ⟨hz, h⟩, fun h => h.2⟩
      have h2 : F (inv Qs x) ≠ 0 := fun e => hz (F.injective (e.trans F0.symm))
      rw [h1, hF, hG]
      exact ⟨fun h => h.2, fun h => ⟨h2, h⟩⟩

theorem exists_G' {W K : Set E} {B : ℝ} (hW0 : ∀ x ∈ W, x 0 ≤ -1 / 2) (k : E ≃ₜ E)
    (hk : ∀ z, z ∈ Inv (W ∪ tent) ↔ k z ∈ Vee) (hB : ∀ x ∈ K, ‖x‖ ≤ B)
    (hK : ∀ x ∈ K, -1 / 4 ≤ x 0) :
    ∃ G : E ≃ₜ E, (∃ ε : ℝ, 0 < ε ∧ ∀ x, ‖x‖ < ε → G x = x) ∧ (∀ x ∈ K, G x = x) ∧
      ∀ x, x ∈ W ∪ tent ↔ G x ∈ eb ∪ tent := by
  obtain ⟨G, ⟨ε, hε, hG⟩, hGA⟩ := exists_G hW0 k hk
  obtain ⟨C, hC, hCf, hCi, hCK⟩ := exists_compress hB hK hε
  have hfix : ∀ x, ‖C x‖ < ε → C.symm (G (C x)) = x := fun x hx => by
    rw [hG _ hx, Homeomorph.symm_apply_apply]
  have ht : ∀ x, x ∈ tent ↔ C x ∈ tent := fun x => by
    obtain ⟨c, hc, e⟩ := hC x
    rw [mem_tent_iff, mem_tent_iff, hCi, e, cone_vee.smul c x hc]
  have hU : ∀ S : Set E, (∀ x ∈ S, x 0 ≤ -1 / 2) → ∀ x, x ∈ S ∪ tent ↔ C x ∈ S ∪ tent := fun S hS x => by
    rw [mem_union, mem_union, ← ht, ← fix_iff C fun x hx => hCf x (hS x hx)]
  have C0 : C 0 = 0 := by obtain ⟨c, -, e⟩ := hC 0; rw [e, smul_zero]
  refine ⟨C.trans (G.trans C.symm), ?_, fun x hx => hfix x (hCK x hx), fun x => ?_⟩
  · obtain ⟨η, hη, h⟩ := Metric.continuous_iff.1 C.continuous 0 ε hε
    refine ⟨η, hη, fun x hx => hfix x ?_⟩
    have := h x (by simpa using hx)
    simpa [C0] using this
  · simp only [Homeomorph.trans_apply]
    rw [hU W hW0, hGA, hU eb (fun x hx => hx.2.1.le) (C.symm _), Homeomorph.apply_symm_apply]

/-- Bending the lower part of the connecting edges onto the tent. -/
theorem exists_M : ∃ M : E ≃ₜ E, (∀ x, x 0 ≤ -1 / 2 → M x = x) ∧ (∀ x, 1 / 2 ≤ x 0 → M x = x) ∧
    (∀ x, M x 0 = x 0) ∧ (∀ x, x 0 ≤ -1 / 4 → (x ∈ legs ↔ M x ∈ tent)) ∧ ∀ x ∈ legs, ‖M x‖ ≤ 1 := by
  let φ : ℝ → ℝ := fun t => max 0 (min (t + 1 / 2) ((1 / 2 - t) / 3))
  let cl : ℝ → ℝ := fun u => max (-1) (min 1 u)
  have hφ0 : ∀ t, 0 ≤ φ t := fun t => le_max_left _ _
  have hφ1 : ∀ t, φ t ≤ 1 / 4 := fun t => by
    refine max_le (by norm_num) ?_
    rcases le_total t (-1 / 4) with h | h
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hcl : ∀ u, |cl u| ≤ 1 := fun u => abs_le.2
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hcl2 : ∀ u t, 0 ≤ t → cl (u + t) ≤ cl u + t := by
    intro u t ht
    refine max_le (by have : (-1 : ℝ) ≤ cl u := le_max_left _ _; linarith) ?_
    have : min 1 u ≤ cl u := le_max_right _ _
    have h2 : min 1 (u + t) ≤ min 1 u + t := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith) le_rfl
    linarith
  obtain ⟨M, hM⟩ := exists_shear e1 (fun x => -(φ (x 0) * cl (2 * x 1))) (by fun_prop) (C := 1 / 4)
    (κ := 1 / 2) (fun x => by
      rw [abs_neg, abs_mul, abs_of_nonneg (hφ0 _)]
      calc _ ≤ 1 / 4 * 1 := mul_le_mul (hφ1 _) (hcl _) (abs_nonneg _) (by norm_num)
        _ = 1 / 4 := by norm_num) (by norm_num)
    (fun x t ht => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1_0, e1_1, mul_zero, add_zero, mul_one]
      have h1 := hcl2 (2 * x 1) (2 * t) (by linarith)
      rw [show 2 * (x 1 + t) = 2 * x 1 + 2 * t by ring]
      have h2 := mul_le_mul_of_nonneg_left h1 (hφ0 (x 0))
      have h3 := mul_le_mul_of_nonneg_right (hφ1 (x 0)) (by linarith : 0 ≤ 2 * t)
      nlinarith)
  have h0 : ∀ x, M x 0 = x 0 := fun x => by rw [hM]; simp
  have h1 : ∀ x, M x 1 = x 1 - φ (x 0) * cl (2 * x 1) := fun x => by rw [hM]; simp; ring
  have h2 : ∀ x, M x 2 = x 2 := fun x => by rw [hM]; simp
  have hzero : ∀ x : E, φ (x 0) = 0 → M x = x := fun x hx =>
    ext3 (h0 x) (by rw [h1, hx]; ring) (h2 x)
  refine ⟨M, fun x hx => hzero x ?_, fun x hx => hzero x ?_, h0, fun x hx => ?_, fun x hx => ?_⟩
  · exact max_eq_left ((min_le_left _ _).trans (by linarith))
  · exact max_eq_left ((min_le_right _ _).trans (by linarith))
  · have hφl : -1 / 2 ≤ x 0 → φ (x 0) = x 0 + 1 / 2 := fun h => by
      simp only [φ]
      rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor
    · rintro ⟨a, b, c⟩
      have c' := abs_le.1 c
      have hp := hφl (by linarith)
      have key : |M x 1| = -x 0 := by
        rw [h1, hp]
        rcases eq_or_eq_neg_of_abs_eq b with e | e
        · have : cl (2 * x 1) = 1 := by simp only [cl, e]; norm_num
          rw [this, e, abs_of_nonneg (by linarith)]; ring
        · have : cl (2 * x 1) = -1 := by simp only [cl, e]; norm_num
          rw [this, e, abs_of_nonpos (by linarith)]; ring
      exact ⟨by rw [h2, a], by rw [h0, key]; ring, by rw [key]; linarith⟩
    · rintro ⟨a, b, c⟩
      rw [h2] at a
      rw [h0] at b
      have hx2 : -1 / 2 ≤ x 0 := by linarith
      have hp := hφl hx2
      rw [h1, hp] at b
      refine ⟨a, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
      rcases le_total 1 (2 * x 1) with h | h
      · have e : cl (2 * x 1) = 1 := by
          simp only [cl]; rw [min_eq_left h]; norm_num
        rw [e, abs_of_nonneg (by linarith)] at b
        rw [abs_of_nonneg (by linarith)]; linarith
      · rcases le_total (2 * x 1) (-1) with h' | h'
        · have e : cl (2 * x 1) = -1 := by
            simp only [cl]; rw [min_eq_right h, max_eq_left h']
          rw [e, abs_of_nonpos (by linarith)] at b
          rw [abs_of_nonpos (by linarith)]; linarith
        · have e : cl (2 * x 1) = 2 * x 1 := by
            simp only [cl]; rw [min_eq_right h, max_eq_right h']
          rw [e] at b
          have e2 : x 1 - (x 0 + 1 / 2) * (2 * x 1) = x 1 * (-2 * x 0) := by ring
          rw [e2, abs_mul, abs_of_nonneg (by linarith : 0 ≤ -2 * x 0)] at b
          have : x 0 * (1 - 2 * |x 1|) = 0 := by linarith
          rcases mul_eq_zero.1 this with h3 | h3
          · linarith
          · linarith
  · obtain ⟨a, b, c⟩ := hx
    rw [norm_eq3, h0, h2, a, abs_zero]
    refine max_le (max_le (by linarith) ?_) zero_le_one
    rw [h1]
    calc |x 1 - φ (x 0) * cl (2 * x 1)| ≤ |x 1| + |φ (x 0) * cl (2 * x 1)| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 4 * 1 := by
        rw [abs_mul, abs_of_nonneg (hφ0 _), b]
        exact add_le_add le_rfl (mul_le_mul (hφ1 _) (hcl _) (abs_nonneg _) (by norm_num))
      _ ≤ 1 := by norm_num

/-- The local theorem. -/
theorem core {W Y : Set E} {B : ℝ} (hW0 : ∀ x ∈ W, x 0 ≤ -1 / 2)
    (hWe : ∀ x ∈ W, |x 1| < 1 / 2 → |x 2| < 1 → x 0 ≤ -3 / 2)
    (hYb : ∀ x ∈ Y, ‖x‖ ≤ B) (hY : ∀ x ∈ Y, 1 / 2 ≤ x 0)
    (h : E ≃ₜ E) (hh : ∀ x, x ∈ W ∪ eb ↔ h x ∈ Circ) :
    AmbientIsotopic (W ∪ legs ∪ Y) (eb ∪ legs ∪ Y) := by
  obtain ⟨T, hT⟩ := exists_tent hWe
  obtain ⟨k, hk⟩ := exists_long (A := W ∪ tent) (T.symm.trans h) (fun x => by
    rw [Homeomorph.trans_apply, ← hh, hT, Homeomorph.apply_symm_apply]) (Or.inr zero_mem_tent)
  obtain ⟨M, hM1, hM2, hM0, hMl, hMb⟩ := exists_M
  let K : Set E := {y | -1 / 4 ≤ y 0 ∧ (M.symm y ∈ legs ∨ y ∈ Y ∨ y ∈ tent)}
  obtain ⟨G, ⟨ε, hε, hGε⟩, hGK, hGA⟩ := exists_G' (K := K) (B := max 1 B) hW0 k hk
    (by
      rintro y ⟨-, hy | hy | hy⟩
      · have := hMb _ hy
        rw [Homeomorph.apply_symm_apply] at this
        exact this.trans (le_max_left _ _)
      · exact (hYb y hy).trans (le_max_right _ _)
      · refine le_trans ?_ (le_max_left _ _)
        obtain ⟨a, b, c⟩ := hy
        rw [norm_eq3, a, b, abs_neg, abs_abs, max_self, abs_zero]
        exact max_le (by linarith) zero_le_one)
    (fun y hy => hy.1)
  have mW : ∀ y, M.symm y ∈ W ↔ y ∈ W := fun y => by
    rw [fix_iff M (fun x hx => hM1 x (hW0 x hx)), Homeomorph.apply_symm_apply]
  have mb : ∀ y, M.symm y ∈ eb ↔ y ∈ eb := fun y => by
    rw [fix_iff M (fun x hx => hM1 x hx.2.1.le), Homeomorph.apply_symm_apply]
  have mY : ∀ y, M.symm y ∈ Y ↔ y ∈ Y := fun y => by
    rw [fix_iff M (fun x hx => hM2 x (hY x hx)), Homeomorph.apply_symm_apply]
  have m0 : ∀ y, M.symm y 0 = y 0 := fun y => by
    rw [← hM0 (M.symm y), Homeomorph.apply_symm_apply]
  have low : ∀ y : E, y 0 ≤ -1 / 4 → (M.symm y ∈ legs ↔ y ∈ tent) := fun y hy => by
    rw [hMl _ (by rw [m0]; exact hy), Homeomorph.apply_symm_apply]
  have hKi : ∀ y, G y ∈ K → G y = y := fun y hy => G.injective (hGK _ hy)
  have key : ∀ y, M.symm y ∈ W ∪ legs ∪ Y ↔ M.symm (G y) ∈ eb ∪ legs ∪ Y := by
    intro y
    simp only [mem_union, mW, mY, mb]
    -- a point of the tent image that lies high is fixed
    have high : ∀ y, G y ∈ tent → -1 / 4 < G y 0 → G y = y := fun y h1 h2 =>
      hKi y ⟨h2.le, Or.inr (Or.inr h1)⟩
    have up : y ∈ W ∪ tent → y 0 ≤ -1 / 4 → G y ∈ eb ∨ M.symm (G y) ∈ legs := by
      intro h1 h2
      rcases (hGA y).1 h1 with h3 | h3
      · exact Or.inl h3
      · right
        rcases le_or_gt (G y 0) (-1 / 4) with h4 | h4
        · exact (low _ h4).2 h3
        · rw [high y h3 h4] at h4; linarith
    have down : G y ∈ eb ∪ tent → G y 0 ≤ -1 / 4 → y ∈ W ∨ M.symm y ∈ legs := by
      intro h1 h2
      rcases (hGA y).2 h1 with h3 | h3
      · exact Or.inl h3
      · right
        rcases le_or_gt (y 0) (-1 / 4) with h4 | h4
        · exact (low _ h4).2 h3
        · rw [hGK y ⟨h4.le, Or.inr (Or.inr h3)⟩] at h2; linarith
    constructor
    · rintro ((h1 | h1) | h1)
      · left; exact up (Or.inl h1) (by have := hW0 y h1; linarith)
      · left
        rcases le_or_gt (y 0) (-1 / 4) with h4 | h4
        · exact up (Or.inr ((low y h4).1 h1)) h4
        · right; rwa [hGK y ⟨h4.le, Or.inl h1⟩]
      · right
        rwa [hGK y ⟨by have := hY y h1; linarith, Or.inr (Or.inl h1)⟩]
    · rintro ((h1 | h1) | h1)
      · left; exact down (Or.inl h1) (by have := h1.2.1; linarith)
      · left
        rcases le_or_gt (G y 0) (-1 / 4) with h4 | h4
        · exact down (Or.inr ((low _ h4).1 h1)) h4
        · right; rwa [hKi y ⟨h4.le, Or.inl h1⟩] at h1
      · right
        rwa [hKi y ⟨by have := hY _ h1; linarith, Or.inr (Or.inl h1)⟩] at h1
  let N : E ≃ₜ E := M.trans (G.trans M.symm)
  have hN : N '' (W ∪ legs ∪ Y) = eb ∪ legs ∪ Y := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have := (key (M x)).1 (by rwa [Homeomorph.symm_apply_apply])
      exact this
    · intro hy
      refine ⟨N.symm y, ?_, N.apply_symm_apply y⟩
      have h1 : M.symm (G (M (N.symm y))) = y := N.apply_symm_apply y
      have := (key (M (N.symm y))).2 (by rwa [h1])
      rwa [Homeomorph.symm_apply_apply] at this
  rw [← hN]
  obtain ⟨η, hη, hMη⟩ := Metric.continuous_iff.1 M.continuous (M.symm 0) ε hε
  refine ai_of_id_near N (M.symm 0) hη (fun x hx => ?_) _
  have h1 := hMη x (by rwa [dist_eq_norm])
  rw [Homeomorph.apply_symm_apply, dist_zero_right] at h1
  change M.symm (G (M x)) = x
  rw [hGε _ h1, Homeomorph.symm_apply_apply]

end KnotLB

/-!
# Removing the bump
-/

open Set Filter Topology
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

/-- The bump `eb ∪ legs` can be pushed up to the edge `et`. -/
theorem undo {Y : Set E} (hY : ∀ x ∈ Y, 1 / 2 ≤ x 0)
    (hYe : ∀ x ∈ Y, |x 1| < 1 / 2 → |x 2| < 1 → 3 / 2 ≤ x 0) :
    AmbientIsotopic (eb ∪ legs ∪ Y) (et ∪ Y) := by
  -- horizontal squeeze
  let c : ℝ → ℝ := fun t => max (1 / 2) (min 1 (3 / 4 + t / 2))
  have hc0 : ∀ t, 0 < c t := fun t => lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc1 : ∀ t, 1 / 2 ≤ t → c t = 1 := fun t ht => by
    simp only [c]; rw [min_eq_left (by linarith)]; norm_num
  have hc2 : ∀ t, -1 / 2 ≤ t → t ≤ 1 / 2 → c t = 3 / 4 + t / 2 := fun t h1 h2 => by
    simp only [c]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
  have hcc : Continuous c := by fun_prop
  let H : E ≃ₜ E :=
    { toFun := fun x => ![x 0, c (x 0) * x 1, x 2]
      invFun := fun x => ![x 0, (c (x 0))⁻¹ * x 1, x 2]
      left_inv := fun x => by
        refine ext3 rfl ?_ rfl
        change (c (x 0))⁻¹ * (c (x 0) * x 1) = x 1
        rw [← mul_assoc, inv_mul_cancel₀ (hc0 _).ne', one_mul]
      right_inv := fun x => by
        refine ext3 rfl ?_ rfl
        change c (x 0) * ((c (x 0))⁻¹ * x 1) = x 1
        rw [← mul_assoc, mul_inv_cancel₀ (hc0 _).ne', one_mul]
      continuous_toFun := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_apply 0
        · exact (hcc.comp (continuous_apply 0)).mul (continuous_apply 1)
        · exact continuous_apply 2
      continuous_invFun := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · exact continuous_apply 0
        · exact ((hcc.comp (continuous_apply 0)).inv₀ fun x => (hc0 _).ne').mul (continuous_apply 1)
        · exact continuous_apply 2 }
  have H0 : ∀ x, H x 0 = x 0 := fun x => rfl
  have H1 : ∀ x, H x 1 = c (x 0) * x 1 := fun x => rfl
  have H2 : ∀ x, H x 2 = x 2 := fun x => rfl
  -- vertical push
  let u : ℝ → ℝ := fun t => max (-1 / 2) (4 * |t| - 3 / 2)
  let f : E → ℝ := fun x => max 0 (1 / 2 - u (x 1) - 1 / 2 * max 0 (x 0 - u (x 1)) - |x 2|)
  have hu : ∀ t, -1 / 2 ≤ u t := fun t => le_max_left _ _
  have hu2 : ∀ t, 1 / 2 ≤ |t| → 1 / 2 ≤ u t := fun t ht =>
    le_trans (by linarith) (le_max_right _ _)
  obtain ⟨P, hP⟩ := exists_shear e0 f (by fun_prop) (C := 1) (κ := 1 / 2)
    (fun x => by
      have h1 : (0 : ℝ) ≤ f x := le_max_left _ _
      have h2 : (0 : ℝ) ≤ max 0 (x 0 - u (x 1)) := le_max_left _ _
      rw [abs_of_nonneg h1]
      refine max_le zero_le_one ?_
      linarith [hu (x 1), abs_nonneg (x 2)])
    (by norm_num)
    (fun x t ht => by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0_0, e0_1, e0_2, mul_one, mul_zero,
        add_zero]
      have h1 : max 0 (x 0 + t - u (x 1)) ≤ max 0 (x 0 - u (x 1)) + t :=
        max_le (by linarith [le_max_left 0 (x 0 - u (x 1))])
          (by linarith [le_max_right 0 (x 0 - u (x 1))])
      rw [sub_le_iff_le_add]
      refine max_le ?_ ?_
      · linarith [le_max_left 0 (1 / 2 - u (x 1) - 1 / 2 * max 0 (x 0 + t - u (x 1)) - |x 2|)]
      · linarith [le_max_right 0 (1 / 2 - u (x 1) - 1 / 2 * max 0 (x 0 + t - u (x 1)) - |x 2|)])
  have hPfix : ∀ x, f x = 0 → P x = x := fun x hx => by rw [hP, hx, zero_smul, add_zero]
  have hf0 : ∀ x : E, 3 / 2 ≤ x 0 → f x = 0 := fun x hx => by
    apply max_eq_left
    have h2 : x 0 - u (x 1) ≤ max 0 (x 0 - u (x 1)) := le_max_right _ _
    linarith [hu (x 1), abs_nonneg (x 2)]
  let N : E ≃ₜ E := H.trans P
  have hNY : ∀ x ∈ Y, N x = x := by
    intro x hx
    have h1 : H x = x := ext3 rfl (by rw [H1, hc1 _ (hY x hx), one_mul]) rfl
    change P (H x) = x
    rw [h1]
    apply hPfix
    by_cases h3 : |x 1| < 1 / 2
    · by_cases h4 : |x 2| < 1
      · exact hf0 x (hYe x hx h3 h4)
      · apply max_eq_left
        have h2 : (0 : ℝ) ≤ max 0 (x 0 - u (x 1)) := le_max_left _ _
        linarith [hu (x 1)]
    · apply max_eq_left
      have h2 : (0 : ℝ) ≤ max 0 (x 0 - u (x 1)) := le_max_left _ _
      linarith [hu2 (x 1) (by linarith), abs_nonneg (x 2)]
  -- points of the graph of `u` go to height `1/2`
  have hgraph : ∀ x : E, x 2 = 0 → |x 1| ≤ 1 / 2 → x 0 = u (x 1) →
      P x 0 = 1 / 2 ∧ P x 1 = x 1 ∧ P x 2 = 0 := by
    intro x h2 h1 h0
    have hu3 : u (x 1) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
    have : f x = 1 / 2 - u (x 1) := by
      simp only [f, h2, h0, sub_self, max_self, abs_zero, mul_zero, sub_zero]
      exact max_eq_right (by linarith)
    rw [hP, this]
    refine ⟨by simp [h0], by simp, by simp [h2]⟩
  have hfwd : ∀ x ∈ eb ∪ legs, N x ∈ et := by
    intro x hx
    have hz : H x 2 = 0 ∧ |H x 1| ≤ 1 / 2 ∧ H x 0 = u (H x 1) := by
      rcases hx with ⟨h2, h0, h1⟩ | ⟨h2, h1, h0⟩
      · have hc : c (x 0) = 1 / 2 := by rw [hc2 _ (by linarith) (by linarith), h0]; norm_num
        refine ⟨h2, ?_, ?_⟩
        · rw [H1, hc, abs_mul]; norm_num; linarith
        · rw [H0, H1, hc, h0]
          refine (max_eq_left ?_).symm
          rw [abs_mul]; norm_num; linarith
      · have h0' := abs_le.1 h0
        have hc := hc2 _ (by linarith) h0'.2
        have ha : |H x 1| = (3 / 4 + x 0 / 2) * (1 / 2) := by
          rw [H1, hc, abs_mul, h1, abs_of_pos (by linarith)]
        refine ⟨h2, by rw [ha]; linarith, ?_⟩
        have : u (H x 1) = max (-1 / 2) (4 * |H x 1| - 3 / 2) := rfl
        rw [H0, this, ha, max_eq_right (by linarith)]
        ring
    obtain ⟨a, b, d⟩ := hgraph _ hz.1 hz.2.1 hz.2.2
    exact ⟨d, a, by change |P (H x) 1| ≤ _; rw [b]; exact hz.2.1⟩
  have hbwd : ∀ x, N x ∈ et → x ∈ eb ∪ legs := by
    rintro x ⟨h2, h0, h1⟩
    let y : E := ![u (N x 1), N x 1, 0]
    obtain ⟨a, b, d⟩ := hgraph y rfl h1 rfl
    have e : H x = y := P.injective (ext3 (h0.trans a.symm) b.symm (h2.trans d.symm))
    have x2 : x 2 = 0 := congrFun e 2
    have x0 : x 0 = u (N x 1) := congrFun e 0
    have x1 : c (x 0) * x 1 = N x 1 := congrFun e 1
    have hu3 : u (N x 1) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
    have hc := hc2 (x 0) (by rw [x0]; exact hu _) (by rw [x0]; exact hu3)
    have hpos := hc0 (x 0)
    have x1' : c (x 0) * |x 1| = |N x 1| := by rw [← x1, abs_mul, abs_of_pos hpos]
    rcases le_total |N x 1| (1 / 4) with h | h
    · left
      have hu4 : u (N x 1) = -1 / 2 := max_eq_left (by linarith)
      rw [hu4] at x0
      refine ⟨x2, x0, ?_⟩
      rw [hc, x0] at x1'
      linarith
    · right
      have hu4 : u (N x 1) = 4 * |N x 1| - 3 / 2 := max_eq_right (by linarith)
      rw [hu4] at x0
      refine ⟨x2, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
      rw [hc, x0] at x1'
      have h3 : |N x 1| * (2 * |x 1| - 1) = 0 := by linarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · linarith
      · linarith
  have hN : N '' (eb ∪ legs ∪ Y) = et ∪ Y := by
    ext y
    constructor
    · rintro ⟨x, hx | hx, rfl⟩
      · exact Or.inl (hfwd x hx)
      · right; rwa [hNY x hx]
    · rintro (hy | hy)
      · exact ⟨N.symm y, Or.inl (hbwd _ (by rwa [Homeomorph.apply_symm_apply])), N.apply_symm_apply y⟩
      · exact ⟨y, Or.inr hy, hNY y hy⟩
  rw [← hN]
  refine ai_of_id_near N (![3, 0, 0]) (ε := 1) one_pos (fun x hx => ?_) _
  have h1 : |x 0 - 3| < 1 := lt_of_le_of_lt (norm_le_pi_norm (x - ![3, 0, 0]) 0) hx
  have h2 := (abs_lt.1 h1).1
  have h3 : H x = x := ext3 rfl (by rw [H1, hc1 _ (by linarith), one_mul]) rfl
  change P (H x) = x
  rw [h3, hPfix x (hf0 x (by linarith))]

end KnotLB

/-!
# Lattice edges and closed lattice sequences
-/

open Set
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

/-- Points of `ℤ³`. -/
abbrev Z3 := Fin 3 → ℤ

/-- A lattice point as a point of `ℝ³`. -/
def ct (v : Z3) : E := fun k => (v k : ℝ)

theorem adj_iff {x y : Z3} : Adjacent x y ↔ |x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| = 1 := by
  simp [Adjacent, Fin.sum_univ_three]

theorem adj_symm {x y : Z3} (h : Adjacent x y) : Adjacent y x := by
  rw [adj_iff] at *
  rw [abs_sub_comm (y 0), abs_sub_comm (y 1), abs_sub_comm (y 2)]
  exact h

theorem adj_cases {u v : Z3} (h : Adjacent u v) :
    ∃ k, (v k = u k + 1 ∨ v k = u k - 1) ∧ ∀ j, j ≠ k → v j = u j := by
  rw [adj_iff] at h
  have a0 := abs_nonneg (u 0 - v 0)
  have a1 := abs_nonneg (u 1 - v 1)
  have a2 := abs_nonneg (u 2 - v 2)
  have key : ∀ a b : ℤ, |a - b| = 1 → b = a + 1 ∨ b = a - 1 := fun a b hab => by
    rcases (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).1 hab with h | h
    · right; omega
    · left; omega
  have key0 : ∀ a b : ℤ, |a - b| = 0 → b = a := fun a b hab => by
    have := abs_eq_zero.1 hab; omega
  have hc : (|u 0 - v 0| = 1 ∧ |u 1 - v 1| = 0 ∧ |u 2 - v 2| = 0) ∨
      (|u 0 - v 0| = 0 ∧ |u 1 - v 1| = 1 ∧ |u 2 - v 2| = 0) ∨
      (|u 0 - v 0| = 0 ∧ |u 1 - v 1| = 0 ∧ |u 2 - v 2| = 1) := by omega
  rcases hc with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · refine ⟨0, key _ _ h0, fun j hj => ?_⟩
    fin_cases j
    · exact absurd rfl hj
    · exact key0 _ _ h1
    · exact key0 _ _ h2
  · refine ⟨1, key _ _ h1, fun j hj => ?_⟩
    fin_cases j
    · exact key0 _ _ h0
    · exact absurd rfl hj
    · exact key0 _ _ h2
  · refine ⟨2, key _ _ h2, fun j hj => ?_⟩
    fin_cases j
    · exact key0 _ _ h0
    · exact key0 _ _ h1
    · exact absurd rfl hj

/-- A lattice edge is a degenerate box. -/
theorem mem_edge {u v : Z3} (h : Adjacent u v) (x : E) :
    x ∈ segment ℝ (ct u) (ct v) ↔ ∀ k, min (u k : ℝ) (v k) ≤ x k ∧ x k ≤ max (u k : ℝ) (v k) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩ k
    simp only [ct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := min_le_left (u k : ℝ) (v k)
    have h2 := min_le_right (u k : ℝ) (v k)
    have h3 := le_max_left (u k : ℝ) (v k)
    have h4 := le_max_right (u k : ℝ) (v k)
    constructor
    · calc min (u k : ℝ) (v k) = a * min (u k : ℝ) (v k) + b * min (u k : ℝ) (v k) := by
            rw [← add_mul, hab, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    · calc a * (u k : ℝ) + b * (v k : ℝ) ≤ a * max (u k : ℝ) (v k) + b * max (u k : ℝ) (v k) :=
            add_le_add (mul_le_mul_of_nonneg_left h3 ha) (mul_le_mul_of_nonneg_left h4 hb)
        _ = _ := by rw [← add_mul, hab, one_mul]
  · intro hx
    obtain ⟨k, hk, hj⟩ := adj_cases h
    have hoth : ∀ j, j ≠ k → x j = u j := fun j hjk => by
      have := hx j
      rw [hj j hjk, min_self, max_self] at this
      exact le_antisymm this.2 this.1
    have hxk := hx k
    rcases hk with hk | hk
    · have e : (v k : ℝ) = u k + 1 := by exact_mod_cast hk
      rw [e, min_eq_left (by linarith), max_eq_right (by linarith)] at hxk
      refine ⟨1 - (x k - u k), x k - u k, by linarith, by linarith, by ring, ?_⟩
      ext j
      simp only [ct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk; rw [e]; ring
      · rw [hj j hjk, hoth j hjk]; ring
    · have e : (v k : ℝ) = u k - 1 := by exact_mod_cast hk
      rw [e, min_eq_right (by linarith), max_eq_left (by linarith)] at hxk
      refine ⟨1 - (u k - x k), u k - x k, by linarith, by linarith, by ring, ?_⟩
      ext j
      simp only [ct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hjk : j = k
      · subst hjk; rw [e]; ring
      · rw [hj j hjk, hoth j hjk]; ring

/-- A closed self-avoiding lattice sequence of length `N`. -/
structure Poly (N : ℕ) (f : ℕ → Z3) : Prop where
  three : 3 ≤ N
  clo : f N = f 0
  inj : ∀ j k, j < N → k < N → f j = f k → j = k
  adj : ∀ j, j < N → Adjacent (f j) (f (j + 1))

/-- The curve of such a sequence. -/
def cur (N : ℕ) (f : ℕ → Z3) : Set E := {x | ∃ j, j < N ∧ x ∈ segment ℝ (ct (f j)) (ct (f (j + 1)))}

theorem finRotate_val {n : ℕ} (i : Fin n) : (finRotate n i).val = (i.val + 1) % n := by
  have : NeZero n := ⟨by have := i.isLt; omega⟩
  rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]

/-- The periodic extension of a cyclic sequence. -/
def ext' {n : ℕ} (w : Fin n → Z3) (j : ℕ) : Z3 := if h : 0 < n then w ⟨j % n, Nat.mod_lt _ h⟩ else 0

theorem ext'_lt {n : ℕ} (w : Fin n → Z3) (j : Fin n) : ext' w j.val = w j := by
  have h : 0 < n := j.pos
  simp only [ext', dif_pos h, Nat.mod_eq_of_lt j.isLt]

theorem ext'_mod {n : ℕ} (w : Fin n → Z3) (j : ℕ) : ext' w (j % n) = ext' w j := by
  simp only [ext', Nat.mod_mod]

theorem ext'_add {n : ℕ} (w : Fin n → Z3) (j : ℕ) : ext' w (j + n) = ext' w j := by
  rw [← ext'_mod w (j + n), Nat.add_mod_right, ext'_mod]

theorem ext'_rot {n : ℕ} (w : Fin n → Z3) (j : Fin n) : ext' w (j.val + 1) = w (finRotate n j) := by
  rw [← ext'_lt w (finRotate n j), finRotate_val, ext'_mod]

theorem poly_of_mem {n : ℕ} {w : Fin n → Z3} (h : w ∈ polygons n) : Poly n (ext' w) where
  three := h.1
  clo := by have := ext'_add w 0; rwa [zero_add] at this
  inj j k hj hk e := by
    rw [ext'_lt w ⟨j, hj⟩, ext'_lt w ⟨k, hk⟩] at e
    exact congrArg Fin.val (h.2.1 e)
  adj j hj := by
    rw [ext'_lt w ⟨j, hj⟩, ext'_rot w ⟨j, hj⟩]
    exact h.2.2.2 _

theorem curve_eq {n : ℕ} (w : Fin n → Z3) : curve w = cur n (ext' w) := by
  ext x
  simp only [curve, mem_iUnion, cur, mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, i.isLt, ?_⟩
    rw [ext'_lt, ext'_rot]
    exact hi
  · rintro ⟨j, hj, hx⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [ext'_lt w ⟨j, hj⟩, ext'_rot w ⟨j, hj⟩] at hx
    exact hx

/-- The cyclic sequence given by a closed sequence. -/
def toFin (N : ℕ) (f : ℕ → Z3) : Fin N → Z3 := fun j => f j

theorem toFin_rot {N : ℕ} {f : ℕ → Z3} (hf : f N = f 0) (j : Fin N) :
    toFin N f (finRotate N j) = f (j + 1) := by
  simp only [toFin, finRotate_val]
  have hj := j.isLt
  rcases Nat.lt_or_ge (j.val + 1) N with h | h
  · rw [Nat.mod_eq_of_lt h]
  · have : j.val + 1 = N := by omega
    rw [this, Nat.mod_self, hf]

theorem toFin_mem {N : ℕ} {f : ℕ → Z3} (hf : Poly N f) (h0 : f 0 = 0) : toFin N f ∈ polygons N := by
  refine ⟨hf.three, fun i j e => Fin.ext (hf.inj _ _ i.isLt j.isLt e), fun i hi => ?_, fun i => ?_⟩
  · simp only [toFin, hi, h0]
  · rw [toFin_rot hf.clo]
    exact hf.adj _ i.isLt

theorem curve_toFin {N : ℕ} {f : ℕ → Z3} (hf : f N = f 0) : curve (toFin N f) = cur N f := by
  ext x
  simp only [curve, mem_iUnion, cur, mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, i.isLt, ?_⟩
    rw [toFin_rot hf] at hi
    exact hi
  · rintro ⟨j, hj, hx⟩
    refine ⟨⟨j, hj⟩, ?_⟩
    rw [toFin_rot hf]
    exact hx

end KnotLB

/-!
# The unit square is a circle up to homeomorphism of space
-/

open Set
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

theorem exists_fin4 {P : Fin 4 → Prop} : (∃ i, P i) ↔ P 0 ∨ P 1 ∨ P 2 ∨ P 3 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  · rintro (h | h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩]

theorem mem_square (x : E) :
    x ∈ curve square ↔ x 2 = 0 ∧ max |x 0 - 1 / 2| |x 1 - 1 / 2| = 1 / 2 := by
  have e : x ∈ curve square ↔ ∃ i : Fin 4,
      x ∈ segment ℝ (ct (square i)) (ct (square (finRotate 4 i))) := by
    simp only [curve, mem_iUnion]; rfl
  have r0 : finRotate 4 0 = 1 := by decide
  have r1 : finRotate 4 1 = 2 := by decide
  have r2 : finRotate 4 2 = 3 := by decide
  have r3 : finRotate 4 3 = 0 := by decide
  have s0 : square 0 = ![0, 0, 0] := rfl
  have s1 : square 1 = ![1, 0, 0] := rfl
  have s2 : square 2 = ![1, 1, 0] := rfl
  have s3 : square 3 = ![0, 1, 0] := rfl
  rw [e, exists_fin4, r0, r1, r2, r3, s0, s1, s2, s3, mem_edge (by simp [adj_iff]),
    mem_edge (by simp [adj_iff]), mem_edge (by simp [adj_iff]), mem_edge (by simp [adj_iff])]
  simp only [Fin.forall_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Int.cast_zero, Int.cast_one, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    min_self, max_self]
  have m1 : min (0 : ℝ) 1 = 0 := by norm_num
  have m2 : min (1 : ℝ) 0 = 0 := by norm_num
  have m3 : max (0 : ℝ) 1 = 1 := by norm_num
  have m4 : max (1 : ℝ) 0 = 1 := by norm_num
  simp only [m1, m2, m3, m4]
  constructor
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · refine ⟨le_antisymm h2.2 h2.1, ?_⟩
      have : x 1 = 0 := le_antisymm h1.2 h1.1
      rw [this, max_eq_right]
      · norm_num
      · rw [abs_le]; constructor <;> norm_num <;> linarith
    · refine ⟨le_antisymm h2.2 h2.1, ?_⟩
      have : x 0 = 1 := le_antisymm h0.2 h0.1
      rw [this, max_eq_left]
      · norm_num
      · rw [abs_le]; constructor <;> norm_num <;> linarith
    · refine ⟨le_antisymm h2.2 h2.1, ?_⟩
      have : x 1 = 1 := le_antisymm h1.2 h1.1
      rw [this, max_eq_right]
      · norm_num
      · rw [abs_le]; constructor <;> norm_num <;> linarith
    · refine ⟨le_antisymm h2.2 h2.1, ?_⟩
      have : x 0 = 0 := le_antisymm h0.2 h0.1
      rw [this, max_eq_left]
      · norm_num
      · rw [abs_le]; constructor <;> norm_num <;> linarith
  · rintro ⟨h2, h⟩
    have a0 : |x 0 - 1 / 2| ≤ 1 / 2 := (le_max_left _ _).trans h.le
    have a1 : |x 1 - 1 / 2| ≤ 1 / 2 := (le_max_right _ _).trans h.le
    rw [abs_le] at a0 a1
    have b2 : (0 : ℝ) ≤ x 2 ∧ x 2 ≤ 0 := ⟨h2.ge, h2.le⟩
    rcases max_choice |x 0 - 1 / 2| |x 1 - 1 / 2| with e | e
    · rw [e] at h
      rcases (abs_eq (by norm_num)).1 h with h' | h'
      · right; left; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, b2⟩
      · right; right; right; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, b2⟩
    · rw [e] at h
      rcases (abs_eq (by norm_num)).1 h with h' | h'
      · right; right; left; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, b2⟩
      · left; exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, b2⟩

theorem norm_eq2 (z : Fin 2 → ℝ) : ‖z‖ = max |z 0| |z 1| := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    fin_cases i <;> simp [Real.norm_eq_abs]
  · exact max_le (norm_le_pi_norm z 0) (norm_le_pi_norm z 1)

/-- The round disc in the plane. -/
def Disc : Set (Fin 2 → ℝ) := {p | p 0 ^ 2 + p 1 ^ 2 ≤ 1}

theorem disc_facts : Convex ℝ Disc ∧ (interior Disc).Nonempty ∧ Bornology.IsVonNBounded ℝ Disc ∧
    frontier Disc = {p | p 0 ^ 2 + p 1 ^ 2 = 1} := by
  let φ := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have hn : ∀ p : Fin 2 → ℝ, ‖φ p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := fun p => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [φ]
  have e : Disc = φ ⁻¹' Metric.closedBall 0 1 := by
    ext p
    rw [mem_preimage, mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), hn]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e]
    exact (convex_closedBall _ _).linear_preimage φ.toLinearEquiv.toLinearMap
  · refine ⟨0, mem_interior_iff_mem_nhds.2 ?_⟩
    rw [e]
    exact φ.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.closedBall_mem_nhds _ one_pos)
  · rw [NormedSpace.isVonNBounded_iff]
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset fun p hp => ?_
    have hp' : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := hp
    rw [mem_closedBall_zero_iff, norm_eq2]
    exact max_le (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (p 1)]))
      (abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg (p 0)]))
  · have h1 := φ.toHomeomorph.preimage_frontier (Metric.closedBall 0 1)
    rw [frontier_closedBall _ one_ne_zero] at h1
    have h2 : (φ.toHomeomorph ⁻¹' Metric.closedBall 0 1) = Disc := e.symm
    rw [h2] at h1
    rw [← h1]
    ext p
    rw [mem_preimage, mem_sphere_zero_iff_norm]
    change ‖φ p‖ = 1 ↔ p 0 ^ 2 + p 1 ^ 2 = 1
    rw [← hn]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).symm

theorem exists_circ : ∃ H : E ≃ₜ E, ∀ x, x ∈ curve square ↔ H x ∈ Circ := by
  obtain ⟨h1, h2, h3, h4⟩ := disc_facts
  obtain ⟨e, -, -, he⟩ := exists_homeomorph_image_eq
    (s := Metric.closedBall (fun _ : Fin 2 => (1 / 2 : ℝ)) (1 / 2)) (convex_closedBall _ _)
    ⟨_, mem_interior_iff_mem_nhds.2 (Metric.closedBall_mem_nhds _ (by norm_num))⟩
    ((NormedSpace.isVonNBounded_iff ℝ).2 Metric.isBounded_closedBall) h1 h2 h3
  rw [frontier_closedBall _ (by norm_num), h4] at he
  let pr : E → (Fin 2 → ℝ) := fun x => ![x 0, x 1]
  have hpr : Continuous pr := by
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact continuous_apply 0
    · exact continuous_apply 1
  let H : E ≃ₜ E :=
    { toFun := fun x => ![e (pr x) 0, e (pr x) 1, x 2]
      invFun := fun x => ![e.symm (pr x) 0, e.symm (pr x) 1, x 2]
      left_inv := fun x => by
        have : pr ![e (pr x) 0, e (pr x) 1, x 2] = e (pr x) := by
          ext i; fin_cases i <;> rfl
        simp only [this, Homeomorph.symm_apply_apply]
        ext i; fin_cases i <;> rfl
      right_inv := fun x => by
        have : pr ![e.symm (pr x) 0, e.symm (pr x) 1, x 2] = e.symm (pr x) := by
          ext i; fin_cases i <;> rfl
        simp only [this, Homeomorph.apply_symm_apply]
        ext i; fin_cases i <;> rfl
      continuous_toFun := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · change Continuous fun x => e (pr x) 0
          exact (continuous_apply (0 : Fin 2)).comp (e.continuous.comp hpr)
        · change Continuous fun x => e (pr x) 1
          exact (continuous_apply (1 : Fin 2)).comp (e.continuous.comp hpr)
        · exact continuous_apply 2
      continuous_invFun := by
        refine continuous_pi fun i => ?_
        fin_cases i
        · change Continuous fun x => e.symm (pr x) 0
          exact (continuous_apply (0 : Fin 2)).comp (e.symm.continuous.comp hpr)
        · change Continuous fun x => e.symm (pr x) 1
          exact (continuous_apply (1 : Fin 2)).comp (e.symm.continuous.comp hpr)
        · exact continuous_apply 2 }
  refine ⟨H, fun x => ?_⟩
  have a : max |x 0 - 1 / 2| |x 1 - 1 / 2| = 1 / 2 ↔
      pr x ∈ Metric.sphere (fun _ : Fin 2 => (1 / 2 : ℝ)) (1 / 2) := by
    rw [mem_sphere_iff_norm, norm_eq2]; rfl
  have b : pr x ∈ Metric.sphere (fun _ : Fin 2 => (1 / 2 : ℝ)) (1 / 2) ↔
      e (pr x) 0 ^ 2 + e (pr x) 1 ^ 2 = 1 := by
    have : e (pr x) ∈ {p : Fin 2 → ℝ | p 0 ^ 2 + p 1 ^ 2 = 1} ↔
        pr x ∈ Metric.sphere (fun _ : Fin 2 => (1 / 2 : ℝ)) (1 / 2) := by
      rw [← he]; exact e.injective.mem_set_image
    exact this.symm
  rw [mem_square, a, b]
  rfl

end KnotLB

/-!
# Lattice symmetries that fix the vertical direction
-/

open Set
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

/-- A lattice symmetry fixing the vertical direction and isotopic to the identity. -/
structure Sym where
  z : Z3 ≃+ Z3
  r : E ≃ₜ E
  add : ∀ x y, r (x + y) = r x + r y
  smul : ∀ (t : ℝ) x, r (t • x) = t • r x
  comm : ∀ v, r (ct v) = ct (z v)
  adj : ∀ u v, Adjacent (z u) (z v) ↔ Adjacent u v
  vert : ∀ v, z v 0 = v 0
  iso : ∀ X : Set E, AmbientIsotopic X (r '' X)

/-- The identity. -/
def Sym.one : Sym where
  z := AddEquiv.refl _
  r := Homeomorph.refl _
  add _ _ := rfl
  smul _ _ := rfl
  comm _ := rfl
  adj _ _ := Iff.rfl
  vert _ := rfl
  iso X := by simpa using ai_refl X

/-- The quarter turn. -/
noncomputable def Sym.quarter : Sym where
  z :=
    { toFun := fun v => ![v 0, -v 2, v 1]
      invFun := fun v => ![v 0, v 2, -v 1]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> simp
      map_add' := fun u v => by ext i; fin_cases i <;> (simp; try ring) }
  r := turn
  add x y := by simp only [turn_apply]; ext i; fin_cases i <;> (simp; try ring)
  smul t x := by simp only [turn_apply]; ext i; fin_cases i <;> simp
  comm v := by
    refine funext fun i => ?_
    fin_cases i
    · rfl
    · change -((v 2 : ℤ) : ℝ) = ((-v 2 : ℤ) : ℝ)
      push_cast
      rfl
    · rfl
  adj u v := by
    simp only [adj_iff]
    change |u 0 - v 0| + |(-u 2) - (-v 2)| + |u 1 - v 1| = 1 ↔ _
    have : |(-u 2) - (-v 2)| = |u 2 - v 2| := by
      rw [← abs_neg]; congr 1; ring
    rw [this]
    constructor <;> intro h <;> linarith
  vert v := rfl
  iso X := ai_turn X

/-- Composition. -/
noncomputable def Sym.comp (s t : Sym) : Sym where
  z := s.z.trans t.z
  r := s.r.trans t.r
  add x y := by simp [s.add, t.add]
  smul c x := by simp [s.smul, t.smul]
  comm v := by simp [s.comm, t.comm]
  adj u v := by simp [s.adj, t.adj]
  vert v := by simp [s.vert, t.vert]
  iso X := by
    have := ai_trans (s.iso X) (t.iso (s.r '' X))
    rwa [image_image] at this

/-- The four turns. -/
noncomputable def turns : Fin 4 → Sym :=
  ![Sym.one, Sym.quarter, Sym.quarter.comp Sym.quarter,
    (Sym.quarter.comp Sym.quarter).comp Sym.quarter]

/-- Vertical and horizontal lattice unit vectors. -/
def e0z : Z3 := ![1, 0, 0]
def e1z : Z3 := ![0, 1, 0]

theorem exists_turn {d : Z3} (h0 : d 0 = 0) (h : Adjacent 0 d) : ∃ k, (turns k).z e1z = d := by
  rw [adj_iff, h0] at h
  simp only [Pi.zero_apply, zero_sub, abs_neg, abs_zero, zero_add, sub_zero] at h
  have hq : ∀ v : Z3, Sym.quarter.z v = ![v 0, -v 2, v 1] := fun v => rfl
  have hc : (d 1 = 1 ∧ d 2 = 0) ∨ (d 1 = 0 ∧ d 2 = 1) ∨ (d 1 = -1 ∧ d 2 = 0) ∨ (d 1 = 0 ∧ d 2 = -1) := by
    rcases abs_cases (d 1) with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases abs_cases (d 2) with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      omega
  have hx : ∀ v : Z3, v 0 = d 0 → v 1 = d 1 → v 2 = d 2 → v = d := fun v a b c => by
    ext i; fin_cases i
    · exact a
    · exact b
    · exact c
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨0, hx _ h0.symm h1.symm h2.symm⟩
  · refine ⟨1, hx _ ?_ ?_ ?_⟩
    · exact h0.symm
    · change -(0 : ℤ) = d 1; omega
    · exact h2.symm
  · refine ⟨2, hx _ ?_ ?_ ?_⟩
    · exact h0.symm
    · change -(1 : ℤ) = d 1; omega
    · change -(0 : ℤ) = d 2; omega
  · refine ⟨3, hx _ ?_ ?_ ?_⟩
    · exact h0.symm
    · change -(-(0 : ℤ)) = d 1; omega
    · change -(1 : ℤ) = d 2; omega

theorem Sym.mem_segment (s : Sym) (x a b : E) : s.r x ∈ segment ℝ (s.r a) (s.r b) ↔ x ∈ segment ℝ a b := by
  constructor
  · rintro ⟨c, d, hc, hd, hcd, e⟩
    refine ⟨c, d, hc, hd, hcd, s.r.injective ?_⟩
    rw [s.add, s.smul, s.smul, e]
  · rintro ⟨c, d, hc, hd, hcd, rfl⟩
    exact ⟨c, d, hc, hd, hcd, by rw [s.add, s.smul, s.smul]⟩

theorem ct_add (u v : Z3) : ct (u + v) = ct u + ct v := by
  ext i; simp [ct]

theorem mem_segment_add (x a b c : E) : x + c ∈ segment ℝ (a + c) (b + c) ↔ x ∈ segment ℝ a b := by
  rw [add_comm x, add_comm a, add_comm b]
  exact mem_segment_translate ℝ c

/-- The centre of the local picture relative to the lattice point below it. -/
noncomputable def hh : E := ![1 / 2, 1 / 2, 0]

/-- The map from the local picture to the lattice. -/
noncomputable def Sym.aff (s : Sym) (a : Z3) : E ≃ₜ E :=
  (Homeomorph.addRight hh).trans (s.r.trans (Homeomorph.addRight (ct a)))

theorem Sym.aff_apply (s : Sym) (a : Z3) (x : E) : s.aff a x = s.r (x + hh) + ct a := rfl

theorem Sym.mem_aff (s : Sym) (a p q : Z3) (x : E) :
    s.aff a x ∈ segment ℝ (ct (a + s.z p)) (ct (a + s.z q)) ↔ x + hh ∈ segment ℝ (ct p) (ct q) := by
  rw [aff_apply, add_comm a, add_comm a, ct_add, ct_add, mem_segment_add, ← s.comm, ← s.comm,
    s.mem_segment]

theorem Sym.ai_aff (s : Sym) (a : Z3) (X : Set E) : AmbientIsotopic X (s.aff a '' X) := by
  have h := ai_trans (ai_translate hh X) (ai_trans (s.iso _) (ai_translate (ct a) _))
  rw [image_image, image_image] at h
  exact h

end KnotLB

/-!
# Joining two lattice polygons along facing edges
-/

open Set
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

/-- The joined sequence: after index `i`, the path `v` is inserted one step above the edge
`w i, w (i + 1)`. -/
noncomputable def join (w v : ℕ → Z3) (s : Sym) (i n₀ : ℕ) (j : ℕ) : Z3 :=
  if j ≤ i then w j else if j ≤ i + n₀ then w i + s.z (e0z + v (j - i - 1)) else w (j - n₀)

section

variable {w v : ℕ → Z3} {s : Sym} {i n n₀ : ℕ}

theorem join_low {j : ℕ} (h : j ≤ i) : join w v s i n₀ j = w j := by simp [join, h]

theorem join_mid {t : ℕ} (h : t < n₀) : join w v s i n₀ (i + 1 + t) = w i + s.z (e0z + v t) := by
  have h1 : ¬ i + 1 + t ≤ i := by omega
  have h2 : i + 1 + t ≤ i + n₀ := by omega
  have h3 : i + 1 + t - i - 1 = t := by omega
  simp only [join, if_neg h1, if_pos h2, h3]

theorem join_high {t : ℕ} (h : i < t) : join w v s i n₀ (t + n₀) = w t := by
  have h1 : ¬ t + n₀ ≤ i := by omega
  have h2 : ¬ t + n₀ ≤ i + n₀ := by omega
  simp only [join, if_neg h1, if_neg h2, Nat.add_sub_cancel]

/-- Hypotheses on the data of a join. -/
structure JoinData (w v : ℕ → Z3) (s : Sym) (i n n₀ : ℕ) : Prop where
  hw : Poly n w
  hv : Poly n₀ v
  hi : i < n
  top : ∀ j, w j 0 ≤ w i 0
  dir : w (i + 1) = w i + s.z e1z
  v0 : v 0 = 0
  v1 : v (n₀ - 1) = e1z
  bot : ∀ j, 0 ≤ v j 0

theorem adj_add (a u v : Z3) : Adjacent (a + u) (a + v) ↔ Adjacent u v := by
  simp [Adjacent]

theorem join_mid0 (t : ℕ) : (w i + s.z (e0z + v t)) 0 = w i 0 + 1 + v t 0 := by
  have h1 : e0z 0 = 1 := rfl
  rw [Pi.add_apply, s.vert, Pi.add_apply, h1]
  ring

theorem JoinData.poly (D : JoinData w v s i n n₀) : Poly (n + n₀) (join w v s i n₀) := by
  have hn := D.hw.three
  have hn0 := D.hv.three
  have hi := D.hi
  -- every index is low, middle or high
  have tri : ∀ j, j < n + n₀ → j ≤ i ∨ (∃ t, t < n₀ ∧ j = i + 1 + t) ∨ ∃ t, i < t ∧ t < n ∧ j = t + n₀ := by
    intro j hj
    by_cases h1 : j ≤ i
    · exact Or.inl h1
    · by_cases h2 : j ≤ i + n₀
      · exact Or.inr (Or.inl ⟨j - i - 1, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨j - n₀, by omega, by omega, by omega⟩)
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [join_high hi, join_low (Nat.zero_le _), D.hw.clo]
  · -- injectivity
    have lm : ∀ a t, w a ≠ w i + s.z (e0z + v t) := fun a t e => by
      have h1 := congrFun e 0
      rw [join_mid0] at h1
      have h2 := D.top a
      have h3 := D.bot t
      omega
    intro j k hj hk e
    rcases tri j hj with h | ⟨t, ht, rfl⟩ | ⟨t, h1, h2, rfl⟩ <;>
      rcases tri k hk with h' | ⟨t', ht', rfl⟩ | ⟨t', h1', h2', rfl⟩
    · rw [join_low h, join_low h'] at e
      exact D.hw.inj _ _ (by omega) (by omega) e
    · rw [join_low h, join_mid ht'] at e; exact absurd e (lm _ _)
    · rw [join_low h, join_high h1'] at e
      have := D.hw.inj _ _ (by omega) h2' e
      omega
    · rw [join_mid ht, join_low h'] at e; exact absurd e.symm (lm _ _)
    · rw [join_mid ht, join_mid ht'] at e
      have e1 := s.z.injective (add_left_cancel e)
      have := D.hv.inj _ _ ht ht' (add_left_cancel e1)
      omega
    · rw [join_mid ht, join_high h1'] at e; exact absurd e.symm (lm _ _)
    · rw [join_high h1, join_low h'] at e
      have := D.hw.inj _ _ h2 (by omega) e
      omega
    · rw [join_high h1, join_mid ht'] at e; exact absurd e (lm _ _)
    · rw [join_high h1, join_high h1'] at e
      have := D.hw.inj _ _ h2 h2' e
      omega
  · intro j hj
    rcases tri j hj with h | ⟨t, ht, rfl⟩ | ⟨t, h1, h2, rfl⟩
    · rcases h.lt_or_eq with h1 | rfl
      · rw [join_low h, join_low h1]; exact D.hw.adj _ (by omega)
      · have e := join_mid (w := w) (v := v) (s := s) (i := j) (n₀ := n₀) (t := 0) (by omega)
        rw [join_low le_rfl]
        rw [add_zero] at e
        rw [e, D.v0, add_zero]
        nth_rewrite 1 [← add_zero (w j)]
        rw [adj_add, ← map_zero s.z, s.adj]
        simp [adj_iff, e0z]
    · by_cases h1 : t + 1 < n₀
      · rw [join_mid ht, show i + 1 + t + 1 = i + 1 + (t + 1) by ring, join_mid h1, adj_add, s.adj, adj_add]
        exact D.hv.adj t ht
      · have h2 : t = n₀ - 1 := by omega
        rw [join_mid ht, show i + 1 + t + 1 = (i + 1) + n₀ by omega, join_high (by omega), h2, D.v1,
          D.dir, adj_add, s.adj]
        simp [adj_iff, e0z, e1z]
    · rw [join_high h1, show t + n₀ + 1 = (t + 1) + n₀ by ring, join_high (by omega)]
      exact D.hw.adj t h2

/-- The lower part, in local coordinates. -/
def lowPart (w : ℕ → Z3) (s : Sym) (i n : ℕ) : Set E :=
  {x | ∃ j, j < n ∧ j ≠ i ∧ s.aff (w i) x ∈ segment ℝ (ct (w j)) (ct (w (j + 1)))}

/-- The upper part, in local coordinates. -/
def upPart (v : ℕ → Z3) (n₀ : ℕ) : Set E :=
  {x | ∃ t, t + 1 < n₀ ∧ x + hh ∈ segment ℝ (ct (e0z + v t)) (ct (e0z + v (t + 1)))}

theorem hh_vals (x : E) : (x + hh) 0 = x 0 + 1 / 2 ∧ (x + hh) 1 = x 1 + 1 / 2 ∧ (x + hh) 2 = x 2 := by
  refine ⟨rfl, rfl, ?_⟩
  change x 2 + 0 = x 2
  ring

theorem mem_edge3 {p q : Z3} (h : Adjacent p q) (x : E) : x + hh ∈ segment ℝ (ct p) (ct q) ↔
    (min (p 0 : ℝ) (q 0) ≤ x 0 + 1 / 2 ∧ x 0 + 1 / 2 ≤ max (p 0 : ℝ) (q 0)) ∧
    (min (p 1 : ℝ) (q 1) ≤ x 1 + 1 / 2 ∧ x 1 + 1 / 2 ≤ max (p 1 : ℝ) (q 1)) ∧
    (min (p 2 : ℝ) (q 2) ≤ x 2 ∧ x 2 ≤ max (p 2 : ℝ) (q 2)) := by
  obtain ⟨a, b, c⟩ := hh_vals x
  rw [mem_edge h]
  constructor
  · intro H
    have h0 := H 0; have h1 := H 1; have h2 := H 2
    rw [a] at h0; rw [b] at h1; rw [c] at h2
    exact ⟨h0, h1, h2⟩
  · rintro ⟨h0, h1, h2⟩ k
    fin_cases k
    · change _ ≤ (x + hh) 0 ∧ (x + hh) 0 ≤ _; rw [a]; exact h0
    · change _ ≤ (x + hh) 1 ∧ (x + hh) 1 ≤ _; rw [b]; exact h1
    · change _ ≤ (x + hh) 2 ∧ (x + hh) 2 ≤ _; rw [c]; exact h2

theorem mem_eb (x : E) : x ∈ eb ↔ x + hh ∈ segment ℝ (ct 0) (ct e1z) := by
  rw [mem_edge3 (by simp [adj_iff, e1z])]
  simp only [eb, mem_ofPred_eq, e1z, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.cast_zero, Int.cast_one, min_self, max_self]
  rw [abs_le, min_eq_left zero_le_one, max_eq_right zero_le_one]
  constructor
  · rintro ⟨h2, h0, h1⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨h2.ge, h2.le⟩⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨le_antisymm h2.2 h2.1, by linarith, by linarith, by linarith⟩

theorem mem_et (x : E) : x ∈ et ↔ x + hh ∈ segment ℝ (ct e0z) (ct (e0z + e1z)) := by
  rw [mem_edge3 (by simp [adj_iff, e0z, e1z])]
  simp only [et, mem_ofPred_eq, e1z, e0z, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.cast_zero, Int.cast_one, min_self, max_self, add_zero, zero_add]
  rw [abs_le, min_eq_left zero_le_one, max_eq_right zero_le_one]
  constructor
  · rintro ⟨h2, h0, h1⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨h2.ge, h2.le⟩⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨le_antisymm h2.2 h2.1, by linarith, by linarith, by linarith⟩

theorem mem_legs (x : E) : x ∈ legs ↔ x + hh ∈ segment ℝ (ct 0) (ct e0z) ∨
    x + hh ∈ segment ℝ (ct (e0z + e1z)) (ct e1z) := by
  rw [mem_edge3 (by simp [adj_iff, e0z]), mem_edge3 (by simp [adj_iff, e0z, e1z])]
  simp only [legs, mem_ofPred_eq, e1z, e0z, Pi.zero_apply, Pi.add_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_one, min_self, max_self, add_zero,
    zero_add]
  rw [min_eq_left zero_le_one, max_eq_right zero_le_one, min_eq_right zero_le_one,
    max_eq_left zero_le_one]
  constructor
  · rintro ⟨h2, h1, h0⟩
    have h0' := abs_le.1 h0
    rcases (abs_eq (by norm_num)).1 h1 with e | e
    · right
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨h2.ge, h2.le⟩⟩
    · left
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨h2.ge, h2.le⟩⟩
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · have e : x 1 = -(1 / 2) := by linarith
      exact ⟨le_antisymm h2.2 h2.1, by rw [e]; norm_num, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · have e : x 1 = 1 / 2 := by linarith
      exact ⟨le_antisymm h2.2 h2.1, by rw [e]; norm_num, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- A lattice edge that passes through the open middle region lies along the joining direction. -/
theorem edge_middle {p q : Z3} (h : Adjacent p q) {x : E} (hx : x + hh ∈ segment ℝ (ct p) (ct q))
    (h1 : |x 1| < 1 / 2) (h2 : |x 2| < 1) :
    p 2 = 0 ∧ q 2 = 0 ∧ q 0 = p 0 ∧ x 0 + 1 / 2 = p 0 ∧ ((p 1 = 0 ∧ q 1 = 1) ∨ (p 1 = 1 ∧ q 1 = 0)) := by
  rw [mem_edge3 h] at hx
  obtain ⟨hx0, hx1, hx2⟩ := hx
  rw [abs_lt] at h1 h2
  obtain ⟨k, hk, hj⟩ := adj_cases h
  have hk1 : k = 1 := by
    by_contra hne
    have e := hj 1 (fun e => hne e.symm)
    rw [e, min_self, max_self] at hx1
    have a1 : (0 : ℝ) < p 1 := by linarith
    have a2 : (p 1 : ℝ) < 1 := by linarith
    have b1 : 0 < p 1 := by exact_mod_cast a1
    have b2 : p 1 < 1 := by exact_mod_cast a2
    omega
  subst hk1
  have e0 := hj 0 (by decide)
  have e2 := hj 2 (by decide)
  rw [e0, min_self, max_self] at hx0
  rw [e2, min_self, max_self] at hx2
  have p2 : p 2 = 0 := by
    have a1 : (-1 : ℝ) < p 2 := by linarith
    have a2 : (p 2 : ℝ) < 1 := by linarith
    have b1 : -1 < p 2 := by exact_mod_cast a1
    have b2 : p 2 < 1 := by exact_mod_cast a2
    omega
  refine ⟨p2, by rw [e2, p2], e0, le_antisymm hx0.2 hx0.1, ?_⟩
  rcases hk with hk | hk
  · have e : (q 1 : ℝ) = p 1 + 1 := by exact_mod_cast hk
    rw [e, min_eq_left (by linarith), max_eq_right (by linarith)] at hx1
    have a1 : (p 1 : ℝ) < 1 := by linarith
    have a2 : (-1 : ℝ) < p 1 := by linarith
    have b1 : p 1 < 1 := by exact_mod_cast a1
    have b2 : -1 < p 1 := by exact_mod_cast a2
    left; omega
  · have e : (q 1 : ℝ) = p 1 - 1 := by exact_mod_cast hk
    rw [e, min_eq_right (by linarith), max_eq_left (by linarith)] at hx1
    have a1 : (p 1 : ℝ) < 2 := by linarith
    have a2 : (0 : ℝ) < p 1 := by linarith
    have b1 : p 1 < 2 := by exact_mod_cast a1
    have b2 : 0 < p 1 := by exact_mod_cast a2
    right; omega

end

end KnotLB

/-!
# The joined polygon has the knot type of the second polygon
-/

open Set
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

variable {w v : ℕ → Z3} {s : Sym} {i n n₀ : ℕ}

/-- An edge of the first polygon in local coordinates. -/
theorem JoinData.edge_local (D : JoinData w v s i n n₀) {j : ℕ} (hj : j < n) :
    ∃ p q : Z3, Adjacent p q ∧ w j = w i + s.z p ∧ w (j + 1) = w i + s.z q ∧
      ∀ x, s.aff (w i) x ∈ segment ℝ (ct (w j)) (ct (w (j + 1))) ↔ x + hh ∈ segment ℝ (ct p) (ct q) := by
  have e : ∀ u : Z3, u = w i + s.z (s.z.symm (u - w i)) := fun u => by simp
  refine ⟨s.z.symm (w j - w i), s.z.symm (w (j + 1) - w i), ?_, e _, e _, fun x => ?_⟩
  · rw [← s.adj, ← adj_add (w i), ← e, ← e]
    exact D.hw.adj j hj
  · rw [← s.mem_aff (w i), ← e, ← e]

theorem JoinData.low0 (D : JoinData w v s i n n₀) : ∀ x ∈ lowPart w s i n, x 0 ≤ -1 / 2 := by
  rintro x ⟨j, hj, -, hx⟩
  obtain ⟨p, q, hpq, e1, e2, h⟩ := D.edge_local hj
  rw [h, mem_edge3 hpq] at hx
  have h1 := D.top j
  have h2 := D.top (j + 1)
  rw [e1, Pi.add_apply, s.vert] at h1
  rw [e2, Pi.add_apply, s.vert] at h2
  have h3 : (p 0 : ℝ) ≤ 0 := by exact_mod_cast (by omega : p 0 ≤ 0)
  have h4 : (q 0 : ℝ) ≤ 0 := by exact_mod_cast (by omega : q 0 ≤ 0)
  have := hx.1.2.trans (max_le h3 h4)
  linarith

theorem ext3z {x y : Z3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem JoinData.lowe (D : JoinData w v s i n n₀) :
    ∀ x ∈ lowPart w s i n, |x 1| < 1 / 2 → |x 2| < 1 → x 0 ≤ -3 / 2 := by
  rintro x ⟨j, hj, hji, hx⟩ h1 h2
  have hn := D.hw.three
  have hi := D.hi
  obtain ⟨p, q, hpq, e1, e2, h⟩ := D.edge_local hj
  rw [h] at hx
  obtain ⟨p2, q2, q0, x0, h3⟩ := edge_middle hpq hx h1 h2
  have h4 := D.top j
  rw [e1, Pi.add_apply, s.vert] at h4
  have hp : p 0 ≤ -1 := by
    by_contra hcon
    have p0 : p 0 = 0 := by omega
    rcases h3 with ⟨p1, q1⟩ | ⟨p1, q1⟩
    · have : p = 0 := ext3z p0 p1 p2
      rw [this, map_zero, add_zero] at e1
      exact hji (D.hw.inj _ _ hj hi e1)
    · have ep : p = e1z := ext3z p0 p1 p2
      have eq : q = 0 := ext3z (q0.trans p0) q1 q2
      rw [ep, ← D.dir] at e1
      rw [eq, map_zero, add_zero] at e2
      have c := D.hw.clo
      rcases Nat.lt_or_ge (i + 1) n with hi1 | hi1
      · have a := D.hw.inj _ _ hj hi1 e1
        rcases Nat.lt_or_ge (j + 1) n with hj1 | hj1
        · have := D.hw.inj _ _ hj1 hi e2; omega
        · have hj2 : j + 1 = n := by omega
          rw [hj2, c] at e2
          have := D.hw.inj _ _ (by omega) hi e2; omega
      · have hi2 : i + 1 = n := by omega
        rw [hi2, c] at e1
        have a := D.hw.inj _ _ hj (by omega) e1
        rw [a] at e2
        have := D.hw.inj _ _ (by omega) hi e2; omega
  have hp' : (p 0 : ℝ) ≤ -1 := by exact_mod_cast hp
  linarith

theorem JoinData.up_adj (D : JoinData w v s i n n₀) {t : ℕ} (ht : t + 1 < n₀) :
    Adjacent (e0z + v t) (e0z + v (t + 1)) := by
  rw [adj_add]; exact D.hv.adj t (by omega)

theorem e0z_add (u : Z3) : (e0z + u) 0 = 1 + u 0 ∧ (e0z + u) 1 = u 1 ∧ (e0z + u) 2 = u 2 := by
  refine ⟨rfl, ?_, ?_⟩
  · change (0 : ℤ) + u 1 = u 1; ring
  · change (0 : ℤ) + u 2 = u 2; ring

theorem JoinData.up0 (D : JoinData w v s i n n₀) : ∀ x ∈ upPart v n₀, 1 / 2 ≤ x 0 := by
  rintro x ⟨t, ht, hx⟩
  rw [mem_edge3 (D.up_adj ht), (e0z_add _).1, (e0z_add _).1] at hx
  have h1 : (1 : ℝ) ≤ ((1 + v t 0 : ℤ) : ℝ) := by exact_mod_cast (by have := D.bot t; omega)
  have h2 : (1 : ℝ) ≤ ((1 + v (t + 1) 0 : ℤ) : ℝ) := by exact_mod_cast (by have := D.bot (t + 1); omega)
  have := (le_min h1 h2).trans hx.1.1
  linarith

theorem JoinData.upe (D : JoinData w v s i n n₀) :
    ∀ x ∈ upPart v n₀, |x 1| < 1 / 2 → |x 2| < 1 → 3 / 2 ≤ x 0 := by
  rintro x ⟨t, ht, hx⟩ h1 h2
  have hn0 := D.hv.three
  obtain ⟨p2, q2, q0, x0, h3⟩ := edge_middle (D.up_adj ht) hx h1 h2
  obtain ⟨a0, a1, a2⟩ := e0z_add (v t)
  obtain ⟨b0, b1, b2⟩ := e0z_add (v (t + 1))
  rw [a0] at q0 x0
  rw [b0] at q0
  rw [a1, b1] at h3
  rw [a2] at p2
  rw [b2] at q2
  have hb := D.bot t
  have hp : 2 ≤ 1 + v t 0 := by
    by_contra hcon
    have v0 : v t 0 = 0 := by omega
    rcases h3 with ⟨p1, q1⟩ | ⟨p1, q1⟩
    · have e1 : v t = v 0 := by rw [D.v0]; exact ext3z v0 p1 p2
      have e2 : v (t + 1) = v (n₀ - 1) := by rw [D.v1]; exact ext3z (by rw [show e1z 0 = 0 from rfl]; omega) q1 q2
      have := D.hv.inj _ _ (by omega) (by omega) e1
      have := D.hv.inj _ _ ht (by omega) e2
      omega
    · have e1 : v t = v (n₀ - 1) := by rw [D.v1]; exact ext3z v0 p1 p2
      have := D.hv.inj _ _ (by omega) (by omega) e1
      omega
  have hp' : (2 : ℝ) ≤ ((1 + v t 0 : ℤ) : ℝ) := by exact_mod_cast hp
  linarith

theorem up_bdd (v : ℕ → Z3) (n₀ : ℕ) : ∃ B : ℝ, ∀ x ∈ upPart v n₀, ‖x‖ ≤ B := by
  let S : ℝ := ∑ j ∈ Finset.range (n₀ + 1), ‖ct (e0z + v j)‖
  have hS : ∀ j, j ≤ n₀ → ‖ct (e0z + v j)‖ ≤ S := fun j hj =>
    Finset.single_le_sum (f := fun j => ‖ct (e0z + v j)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_range.2 (by omega))
  refine ⟨S + S + ‖hh‖, ?_⟩
  rintro x ⟨t, ht, a, b, ha, hb, hab, e⟩
  have h1 : ‖x + hh‖ ≤ S + S := by
    rw [← e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      have := hS t (by omega)
      nlinarith [norm_nonneg (ct (e0z + v t))]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      have := hS (t + 1) (by omega)
      nlinarith [norm_nonneg (ct (e0z + v (t + 1)))]
  calc ‖x‖ = ‖(x + hh) - hh‖ := by simp
    _ ≤ ‖x + hh‖ + ‖hh‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- The first polygon in local coordinates. -/
theorem JoinData.mem_cur (D : JoinData w v s i n n₀) (x : E) :
    x ∈ lowPart w s i n ∪ eb ↔ s.aff (w i) x ∈ cur n w := by
  have he : x ∈ eb ↔ s.aff (w i) x ∈ segment ℝ (ct (w i)) (ct (w (i + 1))) := by
    have := s.mem_aff (w i) 0 e1z x
    rw [map_zero, add_zero, ← D.dir] at this
    rw [this, mem_eb]
  constructor
  · rintro (⟨j, hj, -, hx⟩ | hx)
    · exact ⟨j, hj, hx⟩
    · exact ⟨i, D.hi, he.1 hx⟩
  · rintro ⟨j, hj, hx⟩
    by_cases hji : j = i
    · subst hji; exact Or.inr (he.2 hx)
    · exact Or.inl ⟨j, hj, hji, hx⟩

/-- The joined polygon in local coordinates. -/
theorem JoinData.mem_join (D : JoinData w v s i n n₀) (x : E) :
    x ∈ lowPart w s i n ∪ legs ∪ upPart v n₀ ↔ s.aff (w i) x ∈ cur (n + n₀) (join w v s i n₀) := by
  have hn := D.hw.three
  have hn0 := D.hv.three
  have hi := D.hi
  -- the two connecting edges
  have hA : x + hh ∈ segment ℝ (ct 0) (ct e0z) ↔ s.aff (w i) x ∈
      segment ℝ (ct (join w v s i n₀ i)) (ct (join w v s i n₀ (i + 1))) := by
    have h1 := join_mid (w := w) (v := v) (s := s) (i := i) (n₀ := n₀) (t := 0) (by omega)
    rw [add_zero, D.v0, add_zero] at h1
    have := s.mem_aff (w i) 0 e0z x
    rw [map_zero, add_zero] at this
    rw [join_low le_rfl, h1, this]
  have hB : x + hh ∈ segment ℝ (ct (e0z + e1z)) (ct e1z) ↔ s.aff (w i) x ∈
      segment ℝ (ct (join w v s i n₀ (i + n₀))) (ct (join w v s i n₀ (i + n₀ + 1))) := by
    have h1 := join_mid (w := w) (v := v) (s := s) (i := i) (n₀ := n₀) (t := n₀ - 1) (by omega)
    rw [show i + 1 + (n₀ - 1) = i + n₀ by omega, D.v1] at h1
    have h2 := join_high (w := w) (v := v) (s := s) (i := i) (n₀ := n₀) (t := i + 1) (by omega)
    rw [show i + 1 + n₀ = i + n₀ + 1 by ring, D.dir] at h2
    rw [h1, h2, s.mem_aff]
  constructor
  · rintro ((⟨j, hj, hji, hx⟩ | hx) | ⟨t, ht, hx⟩)
    · rcases Nat.lt_or_gt_of_ne hji with h | h
      · refine ⟨j, by omega, ?_⟩
        rw [join_low h.le, join_low h]; exact hx
      · refine ⟨j + n₀, by omega, ?_⟩
        rw [join_high h, show j + n₀ + 1 = (j + 1) + n₀ by ring, join_high (by omega)]; exact hx
    · rcases (mem_legs x).1 hx with h | h
      · exact ⟨i, by omega, hA.1 h⟩
      · exact ⟨i + n₀, by omega, hB.1 h⟩
    · refine ⟨i + 1 + t, by omega, ?_⟩
      rw [join_mid (by omega), show i + 1 + t + 1 = i + 1 + (t + 1) by ring, join_mid ht, s.mem_aff]
      exact hx
  · rintro ⟨j, hj, hx⟩
    rcases lt_trichotomy j i with h | rfl | h
    · rw [join_low h.le, join_low h] at hx
      exact Or.inl (Or.inl ⟨j, by omega, by omega, hx⟩)
    · exact Or.inl (Or.inr ((mem_legs x).2 (Or.inl (hA.2 hx))))
    · rcases lt_trichotomy j (i + n₀) with h' | rfl | h'
      · obtain ⟨t, rfl⟩ : ∃ t, j = i + 1 + t := ⟨j - i - 1, by omega⟩
        have ht : t + 1 < n₀ := by omega
        rw [join_mid (by omega), show i + 1 + t + 1 = i + 1 + (t + 1) by ring, join_mid ht,
          s.mem_aff] at hx
        exact Or.inr ⟨t, ht, hx⟩
      · exact Or.inl (Or.inr ((mem_legs x).2 (Or.inr (hB.2 hx))))
      · obtain ⟨t, rfl⟩ : ∃ t, j = t + n₀ := ⟨j - n₀, by omega⟩
        rw [join_high (by omega), show t + n₀ + 1 = (t + 1) + n₀ by ring, join_high (by omega)] at hx
        exact Or.inl (Or.inl ⟨t, by omega, by omega, hx⟩)

/-- The second polygon in local coordinates. -/
theorem JoinData.mem_up (D : JoinData w v s i n n₀) (x : E) :
    x ∈ et ∪ upPart v n₀ ↔ x + (hh - ct e0z) ∈ cur n₀ v := by
  have hn0 := D.hv.three
  have key : ∀ p q : Z3, x + hh ∈ segment ℝ (ct (e0z + p)) (ct (e0z + q)) ↔
      x + (hh - ct e0z) ∈ segment ℝ (ct p) (ct q) := fun p q => by
    have h1 := mem_segment_add (x + (hh - ct e0z)) (ct p) (ct q) (ct e0z)
    have h2 : x + (hh - ct e0z) + ct e0z = x + hh := by abel
    rw [h2] at h1
    rw [add_comm e0z p, add_comm e0z q, ct_add, ct_add]
    exact h1
  have he : x ∈ et ↔ x + (hh - ct e0z) ∈ segment ℝ (ct (v (n₀ - 1))) (ct (v (n₀ - 1 + 1))) := by
    rw [show n₀ - 1 + 1 = n₀ by omega, D.hv.clo, D.v0, D.v1, segment_symm, ← key, add_zero, mem_et]
  constructor
  · rintro (hx | ⟨t, ht, hx⟩)
    · exact ⟨n₀ - 1, by omega, he.1 hx⟩
    · exact ⟨t, by omega, (key _ _).1 hx⟩
  · rintro ⟨t, ht, hx⟩
    by_cases h : t + 1 < n₀
    · exact Or.inr ⟨t, h, (key _ _).2 hx⟩
    · obtain rfl : t = n₀ - 1 := by omega
      exact Or.inl (he.2 hx)

/-- The joined polygon has the knot type of the second one if the first one is an unknot. -/
theorem JoinData.isotopic (D : JoinData w v s i n n₀) (h : AmbientIsotopic (cur n w) (curve square)) :
    AmbientIsotopic (cur (n + n₀) (join w v s i n₀)) (cur n₀ v) := by
  obtain ⟨g, -, -, hg⟩ := h
  obtain ⟨c, hc⟩ := exists_circ
  obtain ⟨B, hB⟩ := up_bdd v n₀
  have h1 := core (W := lowPart w s i n) (Y := upPart v n₀) D.low0 D.lowe hB D.up0
    ((s.aff (w i)).trans ((g 1).trans c)) (fun x => by
      rw [D.mem_cur, Homeomorph.trans_apply, Homeomorph.trans_apply, ← hc, ← hg]
      exact ((g 1).injective.mem_set_image).symm)
  have h2 := undo (Y := upPart v n₀) D.up0 D.upe
  have h3 := s.ai_aff (w i) (lowPart w s i n ∪ legs ∪ upPart v n₀)
  have e3 : s.aff (w i) '' (lowPart w s i n ∪ legs ∪ upPart v n₀) =
      cur (n + n₀) (join w v s i n₀) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (D.mem_join x).1 hx
    · intro hy
      refine ⟨(s.aff (w i)).symm y, (D.mem_join _).2 ?_, Homeomorph.apply_symm_apply _ _⟩
      rwa [Homeomorph.apply_symm_apply]
  rw [e3] at h3
  have h4 := ai_translate (hh - ct e0z) (et ∪ upPart v n₀)
  have e4 : (fun x => x + (hh - ct e0z)) '' (et ∪ upPart v n₀) = cur n₀ v := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (D.mem_up x).1 hx
    · intro hy
      refine ⟨y - (hh - ct e0z), (D.mem_up _).2 ?_, by simp⟩
      simpa using hy
  rw [e4] at h4
  exact ai_trans (ai_symm h3) (ai_trans h1 (ai_trans h2 h4))

end KnotLB

/-!
# Extreme edges of a lattice polygon
-/

open Set
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

variable {n : ℕ} {f : ℕ → Z3}

theorem per_mod (per : ∀ j, f (j + n) = f j) (j : ℕ) : f (j % n) = f j := by
  have h : ∀ k j, f (j + n * k) = f j := by
    intro k
    induction k with
    | zero => intro j; simp
    | succ k ih => intro j; rw [Nat.mul_succ, ← add_assoc, per, ih]
  conv_rhs => rw [← Nat.mod_add_div j n]
  rw [h]

theorem Poly.inj_mod (hf : Poly n f) (per : ∀ j, f (j + n) = f j) {j k : ℕ} (h : f j = f k) :
    j % n = k % n := by
  have hn : 0 < n := by have := hf.three; omega
  rw [← per_mod per j, ← per_mod per k] at h
  exact hf.inj _ _ (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) h

theorem Poly.adj_all (hf : Poly n f) (per : ∀ j, f (j + n) = f j) (j : ℕ) :
    Adjacent (f j) (f (j + 1)) := by
  have hn : 0 < n := by have := hf.three; omega
  have h := hf.adj (j % n) (Nat.mod_lt _ hn)
  rw [per_mod per] at h
  have e : f (j % n + 1) = f (j + 1) := by
    rw [← per_mod per (j % n + 1), Nat.mod_add_mod, per_mod per]
  rwa [e] at h

/-- Some edge lies in the extreme horizontal plane (`σ = 1`: top, `σ = -1`: bottom). -/
theorem exists_extreme (hf : Poly n f) (per : ∀ j, f (j + n) = f j) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ i, i < n ∧ (∀ j, σ * f j 0 ≤ σ * f i 0) ∧ f (i + 1) 0 = f i 0 := by
  have hn := hf.three
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun j : Fin n => σ * f j 0
  have hmax : ∀ j, σ * f j 0 ≤ σ * f i₀ 0 := fun j => by
    have := hi₀ ⟨j % n, Nat.mod_lt _ (by omega)⟩
    simpa only [per_mod per] using this
  by_cases h1 : f (i₀ + 1) 0 = f i₀ 0
  · exact ⟨i₀, i₀.isLt, hmax, h1⟩
  -- the predecessor
  set k := (i₀.val + n - 1) % n with hk
  have hkn : k < n := Nat.mod_lt _ (by omega)
  have e : f (k + 1) = f i₀ := by
    rw [← per_mod per (k + 1), hk, Nat.mod_add_mod, show i₀.val + n - 1 + 1 = i₀.val + n by omega,
      per_mod per, per]
  have h2 : f k 0 = f i₀ 0 := by
    by_contra h2
    have a1 := hf.adj_all per i₀
    have a2 := hf.adj_all per k
    rw [e] at a2
    have b1 := hmax (i₀ + 1)
    have b2 := hmax k
    rw [adj_iff] at a1 a2
    have c : f k = f (i₀ + 1) := by
      have p0 := abs_nonneg (f i₀ 1 - f (i₀ + 1) 1)
      have p1 := abs_nonneg (f i₀ 2 - f (i₀ + 1) 2)
      have p2 := abs_nonneg (f k 1 - f i₀ 1)
      have p3 := abs_nonneg (f k 2 - f i₀ 2)
      have q1 : 0 < |f i₀ 0 - f (i₀ + 1) 0| := abs_pos.2 (by omega)
      have q2 : 0 < |f k 0 - f i₀ 0| := abs_pos.2 (by omega)
      have r1 : |f i₀ 1 - f (i₀ + 1) 1| = 0 := by omega
      have r2 : |f i₀ 2 - f (i₀ + 1) 2| = 0 := by omega
      have r3 : |f k 1 - f i₀ 1| = 0 := by omega
      have r4 : |f k 2 - f i₀ 2| = 0 := by omega
      have s1 : |f i₀ 0 - f (i₀ + 1) 0| = 1 := by omega
      have s2 : |f k 0 - f i₀ 0| = 1 := by omega
      rw [abs_eq_zero] at r1 r2 r3 r4
      rw [abs_eq (by norm_num)] at s1 s2
      ext l
      fin_cases l
      · change f k 0 = f (i₀ + 1) 0
        rcases hσ with rfl | rfl <;> omega
      · change f k 1 = f (i₀ + 1) 1; omega
      · change f k 2 = f (i₀ + 1) 2; omega
    have m := hf.inj_mod per c
    rw [Nat.mod_eq_of_lt hkn] at m
    have hi := i₀.isLt
    rcases Nat.lt_or_ge (i₀.val + 1) n with h3 | h3
    · rw [Nat.mod_eq_of_lt h3] at m
      rcases Nat.eq_zero_or_pos i₀.val with h4 | h4
      · rw [hk, h4, Nat.mod_eq_of_lt (by omega)] at m; omega
      · have : i₀.val + n - 1 = (i₀.val - 1) + n := by omega
        rw [hk, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at m; omega
    · have h4 : i₀.val + 1 = n := by omega
      rw [h4, Nat.mod_self] at m
      have : i₀.val + n - 1 = (i₀.val - 1) + n := by omega
      rw [hk, this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at m; omega
  exact ⟨k, hkn, fun j => by rw [h2]; exact hmax j, by rw [e, h2]⟩

/-- A polygon can be turned, shifted and re-rooted so that it stands on an edge from `e1z` to `0`. -/
theorem exists_base {n₀ : ℕ} {q : Fin n₀ → Z3} (hq : q ∈ polygons n₀) :
    ∃ v : ℕ → Z3, Poly n₀ v ∧ v 0 = 0 ∧ v (n₀ - 1) = e1z ∧ (∀ j, 0 ≤ v j 0) ∧
      AmbientIsotopic (cur n₀ v) (curve q) := by
  have hf := poly_of_mem hq
  have per := ext'_add q
  set f := ext' q with hfdef
  have hn := hf.three
  obtain ⟨i, hi, hbot, hflat⟩ := exists_extreme hf per (σ := -1) (Or.inr rfl)
  have hadj := hf.adj_all per i
  have hd : Adjacent 0 (f i - f (i + 1)) := by
    rw [adj_iff] at hadj ⊢
    simp only [Pi.zero_apply, Pi.sub_apply, zero_sub, abs_neg]
    exact hadj
  obtain ⟨k, hk⟩ := exists_turn (by rw [Pi.sub_apply, hflat, sub_self]) hd
  set s := turns k with hs
  let v : ℕ → Z3 := fun t => s.z.symm (f (i + 1 + t) - f (i + 1))
  have hv : ∀ t, f (i + 1 + t) = s.z (v t) + f (i + 1) := fun t => by simp [v]
  refine ⟨v, ⟨hn, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [v, per, add_zero]
  · intro a b ha hb e
    have e1 : f (i + 1 + a) = f (i + 1 + b) := by rw [hv, hv, e]
    have := hf.inj_mod per e1
    have := (Nat.ModEq.add_left_cancel' (i + 1) this : a ≡ b [MOD n₀])
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro j _
    have h := hf.adj_all per (i + 1 + j)
    rw [add_assoc (i + 1) j 1, hv, hv] at h
    rw [← s.adj]
    simpa [Adjacent] using h
  · simp [v]
  · simp only [v]
    rw [show i + 1 + (n₀ - 1) = i + n₀ by omega, per, ← hk]
    simp
  · intro j
    have h1 := hbot (i + 1 + j)
    have h2 : v j 0 = f (i + 1 + j) 0 - f (i + 1) 0 := by
      rw [hv j, Pi.add_apply, s.vert]; ring
    rw [h2, hflat]; omega
  · have h1 := ai_trans (s.iso (cur n₀ v)) (ai_translate (ct (f (i + 1))) _)
    rw [image_image] at h1
    have e : (fun x => s.r x + ct (f (i + 1))) '' cur n₀ v = curve q := by
      rw [curve_eq, ← hfdef]
      have key : ∀ t x, s.r x + ct (f (i + 1)) ∈ segment ℝ (ct (f (i + 1 + t))) (ct (f (i + 1 + t + 1))) ↔
          x ∈ segment ℝ (ct (v t)) (ct (v (t + 1))) := fun t x => by
        rw [add_assoc (i + 1) t 1, hv, hv, ct_add, ct_add, mem_segment_add, ← s.comm, ← s.comm,
          s.mem_segment]
      have hsh : ∀ t, ∃ j, j < n₀ ∧ f j = f (i + 1 + t) ∧ f (j + 1) = f (i + 1 + t + 1) := fun t =>
        ⟨(i + 1 + t) % n₀, Nat.mod_lt _ (by omega), per_mod per _, by
          rw [← per_mod per ((i + 1 + t) % n₀ + 1), Nat.mod_add_mod, per_mod per]⟩
      ext y
      constructor
      · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
        obtain ⟨j, hj, e1, e2⟩ := hsh t
        refine ⟨j, hj, ?_⟩
        rw [e1, e2]
        exact (key t x).2 hx
      · rintro ⟨j, hj, hy⟩
        -- choose `t` with `i + 1 + t ≡ j`
        let t := (j + n₀ - (i + 1) % n₀) % n₀
        have ht : t < n₀ := Nat.mod_lt _ (by omega)
        have hm : (i + 1 + t) % n₀ = j := by
          have h3 : (i + 1) % n₀ < n₀ := Nat.mod_lt _ (by omega)
          have : (i + 1 + t) % n₀ = ((i + 1) % n₀ + (j + n₀ - (i + 1) % n₀)) % n₀ := by
            simp only [t]; rw [Nat.add_mod_mod, Nat.mod_add_mod]
          rw [this, show (i + 1) % n₀ + (j + n₀ - (i + 1) % n₀) = j + n₀ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj]
        have e1 : f j = f (i + 1 + t) := by rw [← hm, per_mod per]
        have e2 : f (j + 1) = f (i + 1 + t + 1) := by
          rw [← hm, ← per_mod per ((i + 1 + t) % n₀ + 1), Nat.mod_add_mod, per_mod per]
        rw [e1, e2] at hy
        refine ⟨s.r.symm (y - ct (f (i + 1))), ⟨t, ht, ?_⟩, by simp⟩
        rw [← key]
        simpa using hy
    rwa [e] at h1

end KnotLB

/-!
# The lower bound

`lower_bound`: for every lattice polygon `q` there are `m` and `C > 0` such that
`knotCount (2 * k) square ≤ C * knotCount (2 * (k + m)) q` for all large `k`.
-/

open Set Filter
open OMA.S_knotted_polygon_growth_rate_equals_unknot

namespace KnotLB

theorem adj_bound {u v : Z3} (h : Adjacent u v) (k : Fin 3) : |v k| ≤ |u k| + 1 := by
  obtain ⟨l, hl, hj⟩ := adj_cases h
  by_cases hk : k = l
  · subst hk
    have h1 := abs_nonneg (u k)
    have h2 := le_abs_self (u k)
    have h3 := neg_abs_le (u k)
    rw [abs_le]
    rcases hl with e | e <;> constructor <;> omega
  · rw [hj k hk]; omega

theorem polygons_finite (N : ℕ) : (polygons N).Finite := by
  refine (Set.finite_Icc (fun (_ : Fin N) (_ : Fin 3) => -(N : ℤ)) fun _ _ => (N : ℤ)).subset ?_
  intro w hw
  have hf := poly_of_mem hw
  have hN := hf.three
  have h0 : ext' w 0 = 0 := by
    have h1 := ext'_lt w ⟨0, by omega⟩
    have h2 := hw.2.2.1 ⟨0, by omega⟩ rfl
    exact h1.trans h2
  have hb : ∀ j, j ≤ N → ∀ k, |ext' w j k| ≤ j := by
    intro j
    induction j with
    | zero => intro _ k; rw [h0]; simp
    | succ j ih =>
      intro hj k
      have := adj_bound (hf.adj j (by omega)) k
      have := ih (by omega) k
      push_cast
      omega
  have key : ∀ (j : Fin N) (k : Fin 3), |w j k| ≤ N := fun j k => by
    have := hb j j.isLt.le k
    rw [ext'_lt] at this
    have := j.isLt
    omega
  exact ⟨fun j k => (abs_le.1 (key j k)).1, fun j k => (abs_le.1 (key j k)).2⟩

theorem even_of_poly {n : ℕ} {f : ℕ → Z3} (hf : Poly n f) : Even n := by
  have h : ∀ j, j ≤ n → ∃ c : ℤ, f j 0 + f j 1 + f j 2 = f 0 0 + f 0 1 + f 0 2 + j + 2 * c := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, by simp⟩
    | succ j ih =>
      intro hj
      obtain ⟨c, hc⟩ := ih (by omega)
      obtain ⟨k, hk, ho⟩ := adj_cases (hf.adj j (by omega))
      have hs : f (j + 1) 0 + f (j + 1) 1 + f (j + 1) 2 = f j 0 + f j 1 + f j 2 + 1 ∨
          f (j + 1) 0 + f (j + 1) 1 + f (j + 1) 2 = f j 0 + f j 1 + f j 2 - 1 := by
        fin_cases k
        · have a := ho 1 (by decide); have b := ho 2 (by decide)
          change f (j + 1) 0 = f j 0 + 1 ∨ f (j + 1) 0 = f j 0 - 1 at hk
          omega
        · have a := ho 0 (by decide); have b := ho 2 (by decide)
          change f (j + 1) 1 = f j 1 + 1 ∨ f (j + 1) 1 = f j 1 - 1 at hk
          omega
        · have a := ho 0 (by decide); have b := ho 1 (by decide)
          change f (j + 1) 2 = f j 2 + 1 ∨ f (j + 1) 2 = f j 2 - 1 at hk
          omega
      rcases hs with hs | hs
      · exact ⟨c, by push_cast; omega⟩
      · exact ⟨c - 1, by push_cast; omega⟩
  obtain ⟨c, hc⟩ := h n le_rfl
  rw [hf.clo] at hc
  rw [Nat.even_iff]
  omega

/-- The joined sequence determines the first polygon. -/
theorem join_inj {w₁ w₂ v : ℕ → Z3} {s : Sym} {i₁ i₂ n n₀ : ℕ} (D₁ : JoinData w₁ v s i₁ n n₀)
    (D₂ : JoinData w₂ v s i₂ n n₀)
    (h : ∀ j, j < n + n₀ → join w₁ v s i₁ n₀ j = join w₂ v s i₂ n₀ j) : ∀ j, j < n → w₁ j = w₂ j := by
  have hn0 := D₁.hv.three
  have hi₁ := D₁.hi
  have hi₂ := D₂.hi
  have : Nonempty (Fin n₀) := ⟨⟨0, by omega⟩⟩
  obtain ⟨t, ht⟩ := Finite.exists_max fun j : Fin n₀ => v j 0
  have hV := D₁.bot t
  have upper : ∀ (w : ℕ → Z3) (i : ℕ), JoinData w v s i n n₀ → ∀ j,
      join w v s i n₀ j 0 ≤ w i 0 + 1 + v t 0 := by
    intro w i D j
    have htop := D.top
    unfold join
    split_ifs with a b
    · have := htop j; omega
    · have h1 : j - i - 1 < n₀ := by omega
      rw [join_mid0]
      have := ht ⟨j - i - 1, h1⟩
      simp only at this
      omega
    · have := htop (j - n₀); omega
  have peak : ∀ (w : ℕ → Z3) (i : ℕ), join w v s i n₀ (i + 1 + t) 0 = w i 0 + 1 + v t 0 := by
    intro w i
    rw [join_mid t.isLt, join_mid0]
  have hM : w₁ i₁ 0 = w₂ i₂ 0 := by
    have ht' := t.isLt
    have a := upper w₂ i₂ D₂ (i₁ + 1 + t)
    rw [← h _ (by omega), peak] at a
    have b := upper w₁ i₁ D₁ (i₂ + 1 + t)
    rw [h _ (by omega), peak] at b
    omega
  have first : ∀ (w : ℕ → Z3) (i : ℕ), join w v s i n₀ (i + 1) 0 = w i 0 + 1 := by
    intro w i
    have := join_mid (w := w) (v := v) (s := s) (i := i) (n₀ := n₀) (t := 0) (by omega)
    rw [add_zero] at this
    rw [this, join_mid0, D₁.v0]
    simp
  have hi : i₁ = i₂ := by
    rcases lt_trichotomy i₁ i₂ with hlt | e | hlt
    · exfalso
      have a := first w₁ i₁
      rw [h _ (by omega), join_low (by omega)] at a
      have := D₂.top (i₁ + 1)
      omega
    · exact e
    · exfalso
      have a := first w₂ i₂
      rw [← h _ (by omega), join_low (by omega)] at a
      have := D₁.top (i₂ + 1)
      omega
  subst hi
  intro j hj
  rcases Nat.lt_or_ge i₁ j with hlt | hle
  · have := h (j + n₀) (by omega)
    rwa [join_high hlt, join_high hlt] at this
  · have := h j (by omega)
    rwa [join_low hle, join_low hle] at this

theorem exists_joinData {n n₀ : ℕ} {v : ℕ → Z3} (hv : Poly n₀ v) (v0 : v 0 = 0) (v1 : v (n₀ - 1) = e1z)
    (bot : ∀ j, 0 ≤ v j 0) {w : Fin n → Z3} (hw : w ∈ polygons n) :
    ∃ (i : ℕ) (k : Fin 4), JoinData (ext' w) v (turns k) i n n₀ := by
  have hf := poly_of_mem hw
  have per := ext'_add w
  obtain ⟨i, hi, htop, hflat⟩ := exists_extreme hf per (σ := 1) (Or.inl rfl)
  have hadj := hf.adj_all per i
  have hd : Adjacent 0 (ext' w (i + 1) - ext' w i) := by
    have h2 := adj_symm hadj
    rw [adj_iff] at h2 ⊢
    simp only [Pi.zero_apply, Pi.sub_apply, zero_sub, abs_neg]
    exact h2
  obtain ⟨k, hk⟩ := exists_turn (by rw [Pi.sub_apply, hflat, sub_self]) hd
  exact ⟨i, k, hf, hv, hi, fun j => by simpa using htop j, by rw [hk]; abel, v0, v1, bot⟩

theorem join_mem {n n₀ i : ℕ} {v : ℕ → Z3} {s : Sym} {w : Fin n → Z3} (hw : w ∈ polygons n)
    (D : JoinData (ext' w) v s i n n₀) :
    toFin (n + n₀) (join (ext' w) v s i n₀) ∈ polygons (n + n₀) := by
  have hn := D.hw.three
  have h0 : join (ext' w) v s i n₀ 0 = 0 := by
    have h1 : ext' w 0 = w ⟨0, by omega⟩ := ext'_lt w ⟨0, by omega⟩
    have h2 : w ⟨0, by omega⟩ = 0 := hw.2.2.1 ⟨0, by omega⟩ rfl
    rw [join_low (Nat.zero_le _), h1, h2]
  exact toFin_mem D.poly h0

theorem join_type {n n₀ i : ℕ} {v : ℕ → Z3} {s : Sym} {w : Fin n → Z3} {q : Fin n₀ → Z3}
    (D : JoinData (ext' w) v s i n n₀) (hw : AmbientIsotopic (curve w) (curve square))
    (hvq : AmbientIsotopic (cur n₀ v) (curve q)) :
    AmbientIsotopic (curve (toFin (n + n₀) (join (ext' w) v s i n₀))) (curve q) := by
  rw [curve_toFin D.poly.clo]
  rw [curve_eq] at hw
  exact ai_trans (D.isotopic hw) hvq

end KnotLB

-- Source: https://github.com/csjune/open-math-agents/blob/fd45b8e81478c7377215a21d6c9cff19d5442c22/reductions/knotted-polygon-growth-rate-equals-unknot.R1.lean
-- Rectangle construction by @csjune, checked here independently.
namespace PairedRect
open Filter Topology OMA.S_knotted_polygon_growth_rate_equals_unknot

private lemma finRotate_val_lt {n j : ℕ} (hj : j + 1 < n) :
    finRotate n ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨j + 1, hj⟩ := by
  have : NeZero n := ⟨by omega⟩
  rw [finRotate_apply]
  ext
  change (j + (1 : Fin n).val) % n = j + 1
  have h1 : (1 : Fin n).val = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1, Nat.mod_eq_of_lt hj]

private lemma finRotate_val_last {n : ℕ} (hn : 1 ≤ n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, by omega⟩ := by
  cases n with
  | zero => omega
  | succ m => exact finRotate_last'

private lemma rect_mem_polygons {k : ℕ} (hk : 2 ≤ k) :
    (fun i : Fin (2 * k) =>
      if i.val < k then ![(i.val : ℤ), 0, 0]
      else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]) ∈ polygons (2 * k) := by
  set r : Fin (2 * k) → Fin 3 → ℤ := fun i =>
    if i.val < k then ![(i.val : ℤ), 0, 0]
    else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]
  have hr0_lt : ∀ i : Fin (2 * k), i.val < k → r i 0 = (i.val : ℤ) := by
    intro i hi; simp [r, hi]
  have hr0_ge : ∀ i : Fin (2 * k), ¬ i.val < k → r i 0 = ((2 * k - 1 - i.val : ℕ) : ℤ) := by
    intro i hi; simp [r, hi]
  have hr1_lt : ∀ i : Fin (2 * k), i.val < k → r i 1 = 0 := by
    intro i hi; simp [r, hi]
  have hr1_ge : ∀ i : Fin (2 * k), ¬ i.val < k → r i 1 = 1 := by
    intro i hi; simp [r, hi]
  have hr2 : ∀ i : Fin (2 * k), r i 2 = 0 := by
    intro i; by_cases hi : i.val < k <;> simp [r, hi]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro i j hij
    have h1 := congrFun hij 1
    have h0 := congrFun hij 0
    ext
    by_cases hi : i.val < k <;> by_cases hj : j.val < k
    · rw [hr0_lt i hi, hr0_lt j hj] at h0; omega
    · rw [hr1_lt i hi, hr1_ge j hj] at h1; omega
    · rw [hr1_ge i hi, hr1_lt j hj] at h1; omega
    · rw [hr0_ge i hi, hr0_ge j hj] at h0
      have hi2 := i.isLt
      have hj2 := j.isLt
      omega
  · intro i hi0
    have hlt : i.val < k := by omega
    ext c
    fin_cases c
    · change r i 0 = 0; rw [hr0_lt i hlt, hi0]; rfl
    · change r i 1 = 0; exact hr1_lt i hlt
    · change r i 2 = 0; exact hr2 i
  · intro i
    unfold Adjacent
    rw [Fin.sum_univ_three, hr2, hr2, sub_self, abs_zero, add_zero]
    by_cases h1 : i.val + 1 < k
    · have hi : i.val < k := by omega
      have hrot : finRotate (2 * k) i = ⟨i.val + 1, by omega⟩ := by
        simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) (by omega)
      rw [hrot, hr0_lt i hi, hr0_lt ⟨i.val + 1, by omega⟩ h1,
        hr1_lt i hi, hr1_lt ⟨i.val + 1, by omega⟩ h1]
      have hdiff : ((i.val : ℤ) - ((i.val + 1 : ℕ) : ℤ)) = -1 := by push_cast; ring
      rw [hdiff]
      norm_num
    · by_cases h2 : i.val + 1 = k
      · have hi : i.val < k := by omega
        have hrot : finRotate (2 * k) i = ⟨i.val + 1, by omega⟩ := by
          simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) (by omega)
        have hnot : ¬ (i.val + 1 < k) := by omega
        rw [hrot, hr0_lt i hi, hr0_ge ⟨i.val + 1, by omega⟩ hnot,
          hr1_lt i hi, hr1_ge ⟨i.val + 1, by omega⟩ hnot]
        have hsub : 2 * k - 1 - (i.val + 1) = i.val := by omega
        dsimp only
        rw [hsub]
        norm_num
      · by_cases h3 : i.val + 1 < 2 * k
        · have hi : ¬ (i.val < k) := by omega
          have hrot : finRotate (2 * k) i = ⟨i.val + 1, h3⟩ := by
            simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) h3
          have hnot : ¬ (i.val + 1 < k) := by omega
          rw [hrot, hr0_ge i hi, hr0_ge ⟨i.val + 1, h3⟩ hnot,
            hr1_ge i hi, hr1_ge ⟨i.val + 1, h3⟩ hnot]
          dsimp only
          have hsub : ((2 * k - 1 - i.val : ℕ) : ℤ) - ((2 * k - 1 - (i.val + 1) : ℕ) : ℤ) = 1 := by
            have : 2 * k - 1 - i.val = (2 * k - 1 - (i.val + 1)) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hsub]
          norm_num
        · have hilt := i.isLt
          have hsub : 2 * k - 1 - i.val = 0 := by omega
          have hi : ¬ (i.val < k) := by omega
          have h0lt : 0 < k := by omega
          have hilast : i = ⟨2 * k - 1, by omega⟩ := by ext; dsimp only; omega
          have hrot : finRotate (2 * k) i = ⟨0, by omega⟩ := by
            rw [hilast]
            exact finRotate_val_last (by omega)
          rw [hrot, hr0_ge i hi, hr0_lt ⟨0, by omega⟩ h0lt,
            hr1_ge i hi, hr1_lt ⟨0, by omega⟩ h0lt, hsub]
          norm_num

private lemma curve_rect_eq {k : ℕ} (hk : 2 ≤ k) :
    curve (fun i : Fin (2 * k) =>
      if i.val < k then ![(i.val : ℤ), 0, 0]
      else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]) =
      {p : Fin 3 → ℝ | p 2 = 0 ∧
        ((0 ≤ p 0 ∧ p 0 ≤ ((k - 1 : ℕ) : ℝ) ∧ (p 1 = 0 ∨ p 1 = 1)) ∨
          ((p 0 = 0 ∨ p 0 = ((k - 1 : ℕ) : ℝ)) ∧ 0 ≤ p 1 ∧ p 1 ≤ 1))} := by
  set r : Fin (2 * k) → Fin 3 → ℤ := fun i =>
    if i.val < k then ![(i.val : ℤ), 0, 0]
    else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]
  have hr0_lt : ∀ i : Fin (2 * k), i.val < k → (r i 0 : ℝ) = (i.val : ℝ) := by
    intro i hi; simp [r, hi]
  have hr0_ge : ∀ i : Fin (2 * k), ¬ i.val < k → (r i 0 : ℝ) = ((2 * k - 1 - i.val : ℕ) : ℝ) := by
    intro i hi; simp [r, hi]
  have hr1_lt : ∀ i : Fin (2 * k), i.val < k → (r i 1 : ℝ) = 0 := by
    intro i hi; simp [r, hi]
  have hr1_ge : ∀ i : Fin (2 * k), ¬ i.val < k → (r i 1 : ℝ) = 1 := by
    intro i hi; simp [r, hi]
  have hr2 : ∀ i : Fin (2 * k), (r i 2 : ℝ) = 0 := by
    intro i; by_cases hi : i.val < k <;> simp [r, hi]
  ext p
  simp only [curve, Set.mem_iUnion, segment, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, u, v, hu, hv, huv, hp⟩
    have hp0 : p 0 = u * (r i 0 : ℝ) + v * (r (finRotate (2 * k) i) 0 : ℝ) := by
      have := congrFun hp 0
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hp1 : p 1 = u * (r i 1 : ℝ) + v * (r (finRotate (2 * k) i) 1 : ℝ) := by
      have := congrFun hp 1
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have hp2 : p 2 = u * (r i 2 : ℝ) + v * (r (finRotate (2 * k) i) 2 : ℝ) := by
      have := congrFun hp 2
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this.symm
    have h2eq : p 2 = 0 := by simp [hp2, hr2]
    refine ⟨h2eq, ?_⟩
    by_cases h1 : i.val + 1 < k
    · have hi : i.val < k := by omega
      have hrot : finRotate (2 * k) i = ⟨i.val + 1, by omega⟩ := by
        simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) (by omega)
      rw [hrot, hr0_lt i hi, hr0_lt ⟨i.val + 1, by omega⟩ h1] at hp0
      rw [hrot, hr1_lt i hi, hr1_lt ⟨i.val + 1, by omega⟩ h1] at hp1
      left
      refine ⟨by rw [hp0]; positivity, ?_, Or.inl (by linarith)⟩
      have hi1 : (i.val : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show i.val ≤ k - 1 by omega)
      have hi2 : ((i.val + 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show i.val + 1 ≤ k - 1 by omega)
      dsimp only at hp0
      nlinarith
    · by_cases h2 : i.val + 1 = k
      · have hi : i.val < k := by omega
        have hrot : finRotate (2 * k) i = ⟨i.val + 1, by omega⟩ := by
          simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) (by omega)
        have hnot : ¬ (i.val + 1 < k) := by omega
        rw [hrot, hr0_lt i hi, hr0_ge ⟨i.val + 1, by omega⟩ hnot] at hp0
        rw [hrot, hr1_lt i hi, hr1_ge ⟨i.val + 1, by omega⟩ hnot] at hp1
        dsimp only at hp0
        have hsub1 : i.val = k - 1 := by omega
        have hsub2 : 2 * k - 1 - (i.val + 1) = k - 1 := by omega
        rw [hsub2, hsub1] at hp0
        right
        exact ⟨Or.inr (by nlinarith), by linarith, by linarith⟩
      · by_cases h3 : i.val + 1 < 2 * k
        · have hi : ¬ (i.val < k) := by omega
          have hrot : finRotate (2 * k) i = ⟨i.val + 1, h3⟩ := by
            simpa [Fin.eta] using finRotate_val_lt (n := 2 * k) (j := i.val) h3
          have hnot : ¬ (i.val + 1 < k) := by omega
          rw [hrot, hr0_ge i hi, hr0_ge ⟨i.val + 1, h3⟩ hnot] at hp0
          rw [hrot, hr1_ge i hi, hr1_ge ⟨i.val + 1, h3⟩ hnot] at hp1
          dsimp only at hp0
          left
          refine ⟨by rw [hp0]; positivity, ?_, Or.inr (by linarith)⟩
          have hb1 : ((2 * k - 1 - i.val : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * k - 1 - i.val ≤ k - 1 by omega)
          have hb2 : ((2 * k - 1 - (i.val + 1) : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show 2 * k - 1 - (i.val + 1) ≤ k - 1 by omega)
          nlinarith
        · have hilt := i.isLt
          have hsub : 2 * k - 1 - i.val = 0 := by omega
          have hi : ¬ (i.val < k) := by omega
          have h0lt : 0 < k := by omega
          have hilast : i = ⟨2 * k - 1, by omega⟩ := by ext; dsimp only; omega
          have hrot : finRotate (2 * k) i = ⟨0, by omega⟩ := by
            rw [hilast]
            exact finRotate_val_last (by omega)
          rw [hrot, hr0_ge i hi, hr0_lt ⟨0, by omega⟩ h0lt, hsub] at hp0
          rw [hrot, hr1_ge i hi, hr1_lt ⟨0, by omega⟩ h0lt] at hp1
          dsimp only at hp0
          right
          exact ⟨Or.inl (by simp [hp0]), by linarith, by linarith⟩
  · rintro ⟨hp2, ⟨hp0l, hp0u, hp1 | hp1⟩ | ⟨hp0 | hp0, hp1l, hp1u⟩⟩
    · by_cases htop : p 0 = ((k - 1 : ℕ) : ℝ)
      · refine ⟨⟨k - 1, by omega⟩, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
        ext c
        have hlt : k - 1 < k := by omega
        fin_cases c
        · change (1 : ℝ) * (r ⟨k - 1, by omega⟩ 0 : ℝ) + 0 * _ = p 0
          rw [hr0_lt ⟨k - 1, by omega⟩ hlt, htop]; simp
        · change (1 : ℝ) * (r ⟨k - 1, by omega⟩ 1 : ℝ) + 0 * _ = p 1
          rw [hr1_lt ⟨k - 1, by omega⟩ hlt, hp1]; simp
        · change (1 : ℝ) * (r ⟨k - 1, by omega⟩ 2 : ℝ) + 0 * _ = p 2
          rw [hr2, hp2]; simp
      · have hp0lt : p 0 < ((k - 1 : ℕ) : ℝ) := lt_of_le_of_ne hp0u htop
        set j : ℕ := Nat.floor (p 0)
        have hjle : (j : ℝ) ≤ p 0 := Nat.floor_le hp0l
        have hjlt : p 0 < (j : ℝ) + 1 := Nat.lt_floor_add_one (p 0)
        have hjk : j + 1 < k := by
          have : j < k - 1 := by exact_mod_cast (hjle.trans_lt hp0lt)
          omega
        refine ⟨⟨j, by omega⟩, (j : ℝ) + 1 - p 0, p 0 - (j : ℝ),
          by linarith, by linarith, by ring, ?_⟩
        have hrot : finRotate (2 * k) ⟨j, by omega⟩ = ⟨j + 1, by omega⟩ :=
          finRotate_val_lt (n := 2 * k) (j := j) (by omega)
        rw [hrot]
        have hjlt' : j < k := by omega
        ext c
        fin_cases c
        · change ((j : ℝ) + 1 - p 0) * (r ⟨j, by omega⟩ 0 : ℝ) +
            (p 0 - (j : ℝ)) * (r ⟨j + 1, by omega⟩ 0 : ℝ) = p 0
          rw [hr0_lt ⟨j, by omega⟩ hjlt', hr0_lt ⟨j + 1, by omega⟩ hjk]
          dsimp only; push_cast; ring
        · change ((j : ℝ) + 1 - p 0) * (r ⟨j, by omega⟩ 1 : ℝ) +
            (p 0 - (j : ℝ)) * (r ⟨j + 1, by omega⟩ 1 : ℝ) = p 1
          rw [hr1_lt ⟨j, by omega⟩ hjlt', hr1_lt ⟨j + 1, by omega⟩ hjk, hp1]; ring
        · change ((j : ℝ) + 1 - p 0) * (r ⟨j, by omega⟩ 2 : ℝ) +
            (p 0 - (j : ℝ)) * (r ⟨j + 1, by omega⟩ 2 : ℝ) = p 2
          rw [hr2, hr2, hp2]; ring
    · by_cases htop : p 0 = ((k - 1 : ℕ) : ℝ)
      · refine ⟨⟨k, by omega⟩, 1, 0, zero_le_one, le_rfl, add_zero 1, ?_⟩
        ext c
        have hnot : ¬ (k < k) := lt_irrefl k
        have hsub : 2 * k - 1 - k = k - 1 := by omega
        fin_cases c
        · change (1 : ℝ) * (r ⟨k, by omega⟩ 0 : ℝ) + 0 * _ = p 0
          rw [hr0_ge ⟨k, by omega⟩ hnot, htop]; dsimp only; rw [hsub]; ring
        · change (1 : ℝ) * (r ⟨k, by omega⟩ 1 : ℝ) + 0 * _ = p 1
          rw [hr1_ge ⟨k, by omega⟩ hnot, hp1]; ring
        · change (1 : ℝ) * (r ⟨k, by omega⟩ 2 : ℝ) + 0 * _ = p 2
          rw [hr2, hp2]; ring
      · have hp0lt : p 0 < ((k - 1 : ℕ) : ℝ) := lt_of_le_of_ne hp0u htop
        set j : ℕ := Nat.floor (p 0)
        have hjle : (j : ℝ) ≤ p 0 := Nat.floor_le hp0l
        have hjlt : p 0 < (j : ℝ) + 1 := Nat.lt_floor_add_one (p 0)
        have hjk : j + 1 < k := by
          have : j < k - 1 := by exact_mod_cast (hjle.trans_lt hp0lt)
          omega
        set idx : ℕ := 2 * k - 2 - j
        refine ⟨⟨idx, by omega⟩, p 0 - (j : ℝ), (j : ℝ) + 1 - p 0,
          by linarith, by linarith, by ring, ?_⟩
        have hrot : finRotate (2 * k) ⟨idx, by omega⟩ = ⟨idx + 1, by omega⟩ :=
          finRotate_val_lt (n := 2 * k) (j := idx) (by omega)
        rw [hrot]
        have hnot1 : ¬ (idx < k) := by omega
        have hnot2 : ¬ (idx + 1 < k) := by omega
        have hs1 : 2 * k - 1 - idx = j + 1 := by omega
        have hs2 : 2 * k - 1 - (idx + 1) = j := by omega
        ext c
        fin_cases c
        · change (p 0 - (j : ℝ)) * (r ⟨idx, by omega⟩ 0 : ℝ) +
            ((j : ℝ) + 1 - p 0) * (r ⟨idx + 1, by omega⟩ 0 : ℝ) = p 0
          rw [hr0_ge ⟨idx, by omega⟩ hnot1, hr0_ge ⟨idx + 1, by omega⟩ hnot2]
          dsimp only; rw [hs1, hs2]; push_cast; ring
        · change (p 0 - (j : ℝ)) * (r ⟨idx, by omega⟩ 1 : ℝ) +
            ((j : ℝ) + 1 - p 0) * (r ⟨idx + 1, by omega⟩ 1 : ℝ) = p 1
          rw [hr1_ge ⟨idx, by omega⟩ hnot1, hr1_ge ⟨idx + 1, by omega⟩ hnot2, hp1]; ring
        · change (p 0 - (j : ℝ)) * (r ⟨idx, by omega⟩ 2 : ℝ) +
            ((j : ℝ) + 1 - p 0) * (r ⟨idx + 1, by omega⟩ 2 : ℝ) = p 2
          rw [hr2, hr2, hp2]; ring
    · refine ⟨⟨2 * k - 1, by omega⟩, p 1, 1 - p 1, hp1l, by linarith, by ring, ?_⟩
      have hrot : finRotate (2 * k) ⟨2 * k - 1, by omega⟩ = ⟨0, by omega⟩ :=
        finRotate_val_last (by omega)
      rw [hrot]
      have hnot : ¬ (2 * k - 1 < k) := by omega
      have h0lt : 0 < k := by omega
      ext c
      fin_cases c
      · change p 1 * (r ⟨2 * k - 1, by omega⟩ 0 : ℝ) + (1 - p 1) * (r ⟨0, by omega⟩ 0 : ℝ) = p 0
        rw [hr0_ge ⟨2 * k - 1, by omega⟩ hnot, hr0_lt ⟨0, by omega⟩ h0lt, hp0]
        dsimp only; rw [Nat.sub_self]; norm_num
      · change p 1 * (r ⟨2 * k - 1, by omega⟩ 1 : ℝ) + (1 - p 1) * (r ⟨0, by omega⟩ 1 : ℝ) = p 1
        rw [hr1_ge ⟨2 * k - 1, by omega⟩ hnot, hr1_lt ⟨0, by omega⟩ h0lt]; ring
      · change p 1 * (r ⟨2 * k - 1, by omega⟩ 2 : ℝ) + (1 - p 1) * (r ⟨0, by omega⟩ 2 : ℝ) = p 2
        rw [hr2, hr2, hp2]; ring
    · refine ⟨⟨k - 1, by omega⟩, 1 - p 1, p 1, by linarith, hp1l, by ring, ?_⟩
      have hrot : finRotate (2 * k) ⟨k - 1, by omega⟩ = ⟨k, by omega⟩ := by
        simpa [show k - 1 + 1 = k by omega] using finRotate_val_lt (n := 2 * k) (j := k - 1) (by omega)
      rw [hrot]
      have hlt : k - 1 < k := by omega
      have hnot : ¬ (k < k) := lt_irrefl k
      have hsub : 2 * k - 1 - k = k - 1 := by omega
      ext c
      fin_cases c
      · change (1 - p 1) * (r ⟨k - 1, by omega⟩ 0 : ℝ) + p 1 * (r ⟨k, by omega⟩ 0 : ℝ) = p 0
        rw [hr0_lt ⟨k - 1, by omega⟩ hlt, hr0_ge ⟨k, by omega⟩ hnot, hp0]
        dsimp only; rw [hsub]; ring
      · change (1 - p 1) * (r ⟨k - 1, by omega⟩ 1 : ℝ) + p 1 * (r ⟨k, by omega⟩ 1 : ℝ) = p 1
        rw [hr1_lt ⟨k - 1, by omega⟩ hlt, hr1_ge ⟨k, by omega⟩ hnot]; ring
      · change (1 - p 1) * (r ⟨k - 1, by omega⟩ 2 : ℝ) + p 1 * (r ⟨k, by omega⟩ 2 : ℝ) = p 2
        rw [hr2, hr2, hp2]; ring

private lemma rect_two_eq_square :
    (fun i : Fin (2 * 2) =>
      if i.val < 2 then ![(i.val : ℤ), 0, 0]
      else ![((2 * 2 - 1 - i.val : ℕ) : ℤ), 1, 0]) = square := by
  ext i c
  fin_cases i <;> fin_cases c <;> rfl

private lemma ambientIsotopic_rect_square {k : ℕ} (hk : 2 ≤ k) :
    AmbientIsotopic
      (curve (fun i : Fin (2 * k) =>
        if i.val < k then ![(i.val : ℤ), 0, 0]
        else ![((2 * k - 1 - i.val : ℕ) : ℤ), 1, 0]))
      (curve square) := by
  let a : ℝ := ((k - 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := by
    change (0 : ℝ) < ((k - 1 : ℕ) : ℝ)
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  let s : unitInterval → ℝ := fun t => 1 - (t : ℝ) + (t : ℝ) / a
  have hs_pos : ∀ t : unitInterval, 0 < s t := by
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    by_cases h0 : (t : ℝ) = 0
    · simp [s, h0]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
      have hdivpos : 0 < (t : ℝ) / a := div_pos htpos ha_pos
      linarith
  let h : unitInterval → (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ) := fun t =>
    { toFun := fun p => ![s t * p 0, p 1, p 2]
      invFun := fun p => ![(s t)⁻¹ * p 0, p 1, p 2]
      left_inv := fun p => by
        ext c
        fin_cases c
        · simp [inv_mul_cancel_left₀ (hs_pos t).ne']
        · simp
        · simp
      right_inv := fun p => by
        ext c
        fin_cases c
        · simp [mul_inv_cancel_left₀ (hs_pos t).ne']
        · simp
        · simp
      continuous_toFun := continuous_pi fun c => by fin_cases c <;> fun_prop
      continuous_invFun := continuous_pi fun c => by fin_cases c <;> fun_prop }
  refine ⟨h, ?_, ?_, ?_⟩
  · refine continuous_pi fun c => ?_
    fin_cases c
    · change Continuous fun q : unitInterval × (Fin 3 → ℝ) =>
        (1 - (q.1 : ℝ) + (q.1 : ℝ) / a) * q.2 0
      fun_prop
    · change Continuous fun q : unitInterval × (Fin 3 → ℝ) => q.2 1
      fun_prop
    · change Continuous fun q : unitInterval × (Fin 3 → ℝ) => q.2 2
      fun_prop
  · ext p c
    fin_cases c <;> simp [h, s]
  · rw [curve_rect_eq hk, ← rect_two_eq_square, curve_rect_eq (le_refl 2)]
    ext q
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    have hs1 : s 1 = 1 / a := by simp [s]
    have h2sub : (((2 - 1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [h2sub]
    have hh1 : ∀ (p : Fin 3 → ℝ),
        h 1 p 0 = (1 / a) * p 0 ∧ h 1 p 1 = p 1 ∧ h 1 p 2 = p 2 := by
      intro p
      exact ⟨by change s 1 * p 0 = (1 / a) * p 0; rw [hs1], rfl, rfl⟩
    constructor
    · rintro ⟨p, ⟨hp2, hbody⟩, rfl⟩
      rw [(hh1 p).1, (hh1 p).2.1, (hh1 p).2.2]
      refine ⟨hp2, ?_⟩
      rcases hbody with ⟨hp0l, hp0u, hp1⟩ | ⟨hp0, hp1l, hp1u⟩
      · left
        refine ⟨mul_nonneg (one_div_nonneg.mpr ha_pos.le) hp0l, ?_, hp1⟩
        rw [one_div_mul_eq_div, div_le_one ha_pos]
        exact hp0u
      · right
        refine ⟨?_, hp1l, hp1u⟩
        rcases hp0 with hp0 | hp0
        · left; simp [hp0]
        · right
          rw [hp0]
          exact one_div_mul_cancel ha_pos.ne'
    · rintro ⟨hq2, hbody⟩
      refine ⟨![a * q 0, q 1, q 2], ⟨by simpa using hq2, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rcases hbody with ⟨hq0l, hq0u, hq1⟩ | ⟨hq0, hq1l, hq1u⟩
        · left
          refine ⟨by positivity, ?_, hq1⟩
          change a * q 0 ≤ a
          nlinarith
        · right
          refine ⟨?_, hq1l, hq1u⟩
          rcases hq0 with hq0 | hq0
          · left; simp [hq0]
          · right; simp [hq0, a]
      · ext c
        fin_cases c
        · change h 1 ![a * q 0, q 1, q 2] 0 = q 0
          rw [(hh1 _).1]
          simp only [Matrix.cons_val_zero]
          field_simp [ha_pos.ne']
        · change h 1 ![a * q 0, q 1, q 2] 1 = q 1
          rw [(hh1 _).2.1]; rfl
        · change h 1 ![a * q 0, q 1, q 2] 2 = q 2
          rw [(hh1 _).2.2]; rfl


end PairedRect

namespace KnotLB

open Set Filter Topology OMA.S_knotted_polygon_growth_rate_equals_unknot

/-- Two joins with the same base polygon and the same cut can only differ
on the inserted interval. The root and the orientation agree. -/
theorem paired_distance {n n₀ i : ℕ} {w v z : ℕ → Z3} {s : Sym}
    (D : JoinData w v s i n n₀) (E : JoinData w z s i n n₀) :
    let a := toFin (n + n₀) (join w v s i n₀)
    let b := toFin (n + n₀) (join w z s i n₀)
    hammingDist (fun j => a (finRotate (n + n₀) j) - a j)
      (fun j => b (finRotate (n + n₀) j) - b j) ≤ n₀ + 1 := by
  intro a b
  have he (j : ℕ) (hj : j ≤ i ∨ i + n₀ < j) : join w v s i n₀ j = join w z s i n₀ j := by
    rcases hj with hj | hj
    · rw [join_low hj, join_low hj]
    · simp [join, show ¬ j ≤ i by omega, show ¬ j ≤ i + n₀ by omega]
  unfold hammingDist
  let T := Finset.univ.filter (fun j : Fin (n + n₀) =>
    a (finRotate (n + n₀) j) - a j ≠ b (finRotate (n + n₀) j) - b j)
  change T.card ≤ n₀ + 1
  have hsub : T.image Fin.val ⊆ Finset.Icc i (i + n₀) := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hne := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_Icc]
    by_contra hc
    apply hne
    dsimp only [a,b]
    rw [toFin_rot D.poly.clo, toFin_rot E.poly.clo]
    exact congrArg₂ (· - ·) (he (j.val + 1) (by omega)) (he j.val (by omega))
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Icc] at h
  omega

end KnotLB

namespace KnotProduct
open Set Filter Topology
open OMA.S_knotted_polygon_growth_rate_equals_unknot
open OMA.R_knotted_polygon_growth_rate_equals_unknot_R2

/-- An equal-perimeter rectangle gives nonzero counts at every even length from four. -/
theorem U_pos {k : ℕ} (hk : 2 ≤ k) : 0 < knotCount (2*k) square := by
  unfold knotCount
  have hf : {w ∈ polygons (2*k) | AmbientIsotopic (curve w) (curve square)}.Finite :=
    (poly_finite (2*k)).subset (Set.sep_subset _ _)
  apply (Set.ncard_pos hf).mpr
  exact ⟨_, PairedRect.rect_mem_polygons hk, PairedRect.ambientIsotopic_rect_square hk⟩

end KnotProduct
namespace KnotProduct
open Set Filter Topology
open OMA.S_knotted_polygon_growth_rate_equals_unknot
open OMA.R_knotted_polygon_growth_rate_equals_unknot_R2
open KnotLB

-- The normalization from KnotLB.exists_base, retaining its two labels.
lemma recoded_base {n₀ : ℕ} {q : Fin n₀ → Z3} (hq : q ∈ polygons n₀) :
    ∃ (v : ℕ → Z3) (a : Fin n₀) (b : Fin 4), (∀ j, v j = (turns b).z.symm (ext' q (a.val+1+j) - ext' q (a.val+1))) ∧
      Poly n₀ v ∧ v 0 = 0 ∧ v (n₀ - 1) = e1z ∧ (∀ j, 0 ≤ v j 0) ∧
      AmbientIsotopic (cur n₀ v) (curve q) := by
  have hf := poly_of_mem hq
  have per := ext'_add q
  set f := ext' q with hfdef
  have hn := hf.three
  obtain ⟨i, hi, hbot, hflat⟩ := exists_extreme hf per (σ := -1) (Or.inr rfl)
  have hadj := hf.adj_all per i
  have hd : Adjacent 0 (f i - f (i + 1)) := by
    rw [adj_iff] at hadj ⊢
    simp only [Pi.zero_apply, Pi.sub_apply, zero_sub, abs_neg]
    exact hadj
  obtain ⟨k, hk⟩ := exists_turn (by rw [Pi.sub_apply, hflat, sub_self]) hd
  set s := turns k with hs
  let v : ℕ → Z3 := fun t => s.z.symm (f (i + 1 + t) - f (i + 1))
  have hv : ∀ t, f (i + 1 + t) = s.z (v t) + f (i + 1) := fun t => by simp [v]
  refine ⟨v, ⟨i,hi⟩, k, fun _ => rfl, ⟨hn, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp only [v, per, add_zero]
  · intro a b ha hb e
    have e1 : f (i + 1 + a) = f (i + 1 + b) := by rw [hv, hv, e]
    have := hf.inj_mod per e1
    have := (Nat.ModEq.add_left_cancel' (i + 1) this : a ≡ b [MOD n₀])
    rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · intro j _
    have h := hf.adj_all per (i + 1 + j)
    rw [add_assoc (i + 1) j 1, hv, hv] at h
    rw [← s.adj]
    simpa [Adjacent] using h
  · simp [v]
  · simp only [v]
    rw [show i + 1 + (n₀ - 1) = i + n₀ by omega, per, ← hk]
    simp
  · intro j
    have h1 := hbot (i + 1 + j)
    have h2 : v j 0 = f (i + 1 + j) 0 - f (i + 1) 0 := by
      rw [hv j, Pi.add_apply, s.vert]; ring
    rw [h2, hflat]; omega
  · have h1 := ai_trans (s.iso (cur n₀ v)) (ai_translate (ct (f (i + 1))) _)
    rw [image_image] at h1
    have e : (fun x => s.r x + ct (f (i + 1))) '' cur n₀ v = curve q := by
      rw [curve_eq, ← hfdef]
      have key : ∀ t x, s.r x + ct (f (i + 1)) ∈ segment ℝ (ct (f (i + 1 + t))) (ct (f (i + 1 + t + 1))) ↔
          x ∈ segment ℝ (ct (v t)) (ct (v (t + 1))) := fun t x => by
        rw [add_assoc (i + 1) t 1, hv, hv, ct_add, ct_add, mem_segment_add, ← s.comm, ← s.comm,
          s.mem_segment]
      have hsh : ∀ t, ∃ j, j < n₀ ∧ f j = f (i + 1 + t) ∧ f (j + 1) = f (i + 1 + t + 1) := fun t =>
        ⟨(i + 1 + t) % n₀, Nat.mod_lt _ (by omega), per_mod per _, by
          rw [← per_mod per ((i + 1 + t) % n₀ + 1), Nat.mod_add_mod, per_mod per]⟩
      ext y
      constructor
      · rintro ⟨x, ⟨t, ht, hx⟩, rfl⟩
        obtain ⟨j, hj, e1, e2⟩ := hsh t
        refine ⟨j, hj, ?_⟩
        rw [e1, e2]
        exact (key t x).2 hx
      · rintro ⟨j, hj, hy⟩
        -- choose `t` with `i + 1 + t ≡ j`
        let t := (j + n₀ - (i + 1) % n₀) % n₀
        have ht : t < n₀ := Nat.mod_lt _ (by omega)
        have hm : (i + 1 + t) % n₀ = j := by
          have h3 : (i + 1) % n₀ < n₀ := Nat.mod_lt _ (by omega)
          have : (i + 1 + t) % n₀ = ((i + 1) % n₀ + (j + n₀ - (i + 1) % n₀)) % n₀ := by
            simp only [t]; rw [Nat.add_mod_mod, Nat.mod_add_mod]
          rw [this, show (i + 1) % n₀ + (j + n₀ - (i + 1) % n₀) = j + n₀ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hj]
        have e1 : f j = f (i + 1 + t) := by rw [← hm, per_mod per]
        have e2 : f (j + 1) = f (i + 1 + t + 1) := by
          rw [← hm, ← per_mod per ((i + 1 + t) % n₀ + 1), Nat.mod_add_mod, per_mod per]
        rw [e1, e2] at hy
        refine ⟨s.r.symm (y - ct (f (i + 1))), ⟨t, ht, ?_⟩, by simp⟩
        rw [← key]
        simpa using hy
    rwa [e] at h1


/-- A low and a high endpoint of the inserted block detect its location,
even if both pieces vary. -/
lemma unique_cut {w₁ w₂ v₁ v₂ : ℕ → Z3} {s₁ s₂ : Sym} {i₁ i₂ n m : ℕ}
    (A : JoinData w₁ v₁ s₁ i₁ n m) (B : JoinData w₂ v₂ s₂ i₂ n m)
    (e : ∀ j, j < n + m → join w₁ v₁ s₁ i₁ m j = join w₂ v₂ s₂ i₂ m j) : i₁ = i₂ := by
  have monoCut : ∀ {w v w' v' : ℕ → Z3} {s s' : Sym} {a b : ℕ},
      JoinData w v s a n m → JoinData w' v' s' b n m →
      (∀ j, j < n + m → join w v s a m j = join w' v' s' b m j) → b ≤ a := by
    intro w v w' v' s s' a b D E h
    by_contra! hab
    have hm := D.hv.three
    have ha := D.hi
    have hb := E.hi
    have hh : ∀ t, t < m → w a 0 < join w v s a m (a+1+t) 0 := by
      intro t ht
      rw [join_mid ht,join_mid0]
      have := D.bot t
      omega
    have h1 := hh 0 (by omega)
    rw [add_zero, h _ (by omega), join_low (by omega : a+1 ≤ b)] at h1
    have h2 : w' b 0 < join w' v' s' b m (b+m) 0 := by
      rw [show b+m=b+1+(m-1) by omega, join_mid (by omega : m - 1 < m),join_mid0]
      have := E.bot (m-1)
      omega
    rw [← h _ (by omega), join_high hab] at h2
    have := D.top b
    have := E.top (a+1)
    omega
  exact le_antisymm (monoCut B A (fun j hj => (e j hj).symm)) (monoCut A B e)

lemma recover_shift {m : ℕ} {u u' : Fin m → Z3} (hu : u ∈ polygons m) (hu' : u' ∈ polygons m)
    (a : Fin m) (b : Fin 4)
    (eq : ∀ j, j < m → (turns b).z.symm (ext' u (a.val+1+j) - ext' u (a.val+1)) =
      (turns b).z.symm (ext' u' (a.val+1+j) - ext' u' (a.val+1))) : u = u' := by
  have h (j : Fin m) :
      u j - ext' u (a.val+1) = u' j - ext' u' (a.val+1) := by
    let l := j.val + m - (a.val+1)
    have el : a.val+1+l = j.val + m := by dsimp [l]; omega
    have hm : 0 < m := by omega
    have hd := (turns b).z.symm.injective (eq (l%m) (Nat.mod_lt _ hm))
    have hr (f : Fin m → Z3) : ext' f (a.val+1+l%m) = f j := by
      rw [← ext'_mod f, Nat.add_mod_mod, el, Nat.add_mod_right, ext'_mod, ext'_lt]
    rwa [hr,hr] at hd
  let z : Fin m := ⟨0,lt_of_lt_of_le (by decide : 0 < 3) hu.1⟩
  have e := h z
  rw [hu.2.2.1 z rfl,hu'.2.2.1 z rfl] at e
  have he := sub_right_inj.mp e
  funext j
  have hj := h j
  rw [he] at hj
  exact sub_left_inj.mp hj

/-- In particular, with p the unit square this gives a uniform concatenation
bound for all unknot counts. -/
theorem paired_product (n m : ℕ) {d : ℕ} (p : Fin d → Z3) :
    knotCount n square * knotCount m p ≤ 16 * m * {x ∈ polygons (n+m) | AmbientIsotopic (curve x) (curve p) ∧
      ∃ y ∈ polygons (n+m), AmbientIsotopic (curve y) (curve square) ∧
        hammingDist (fun j => x (finRotate (n+m) j) - x j)
          (fun j => y (finRotate (n+m) j) - y j) ≤ m+1}.ncard := by
  let U := {w ∈ polygons n | AmbientIsotopic (curve w) (curve square)}
  let V := {u ∈ polygons m | AmbientIsotopic (curve u) (curve p)}
  let W := {x ∈ polygons (n+m) | AmbientIsotopic (curve x) (curve p) ∧
      ∃ y ∈ polygons (n+m), AmbientIsotopic (curve y) (curve square) ∧
        hammingDist (fun j => x (finRotate (n+m) j) - x j)
          (fun j => y (finRotate (n+m) j) - y j) ≤ m+1}
  have hW : W.Finite := (poly_finite _).subset (sep_subset _ _)
  let _ : Finite W := hW
  have hex := fun u : V => recoded_base u.property.1
  choose v a b hv using hex
  have hJ := fun z : U × V => exists_joinData (hv z.2).2.1 (hv z.2).2.2.1
    (hv z.2).2.2.2.1 (hv z.2).2.2.2.2.1 z.1.property.1
  choose i k hD using hJ
  have ready : ∀ u : V, ∃ z, Poly m z ∧ z 0 = 0 ∧ z (m-1) = e1z ∧ (∀ j, 0 ≤ z j 0) ∧
      AmbientIsotopic (cur m z) (curve square) := by
    intro u
    have hu := u.property.1
    have h3 := hu.1
    obtain ⟨l,hl⟩ := even_of_poly (poly_of_mem hu)
    have hpos : 0 < knotCount m square := by
      rw [show m = 2*l by omega]
      exact U_pos (by omega)
    have hf : {q ∈ polygons m | AmbientIsotopic (curve q) (curve square)}.Finite :=
      (poly_finite _).subset (sep_subset _ _)
    obtain ⟨q,hq,hqs⟩ := (Set.ncard_pos hf).mp hpos
    obtain ⟨z,hz,z0,z1,hb,hzq⟩ := exists_base hq
    exact ⟨z,hz,z0,z1,hb,ai_trans hzq hqs⟩
  have pair : ∀ x : U × V, ∃ y ∈ polygons (n+m), AmbientIsotopic (curve y) (curve square) ∧
      let g := toFin (n+m) (join (ext' x.1.val) (v x.2) (turns (k x)) (i x) m)
      hammingDist (fun j => g (finRotate (n+m) j) - g j)
          (fun j => y (finRotate (n+m) j) - y j) ≤ m+1 := by
    intro x
    obtain ⟨z,hz,z0,z1,hb,hzs⟩ := ready x.2
    have A := hD x
    have D : JoinData (ext' x.1.val) z (turns (k x)) (i x) n m :=
      ⟨A.hw,hz,A.hi,A.top,A.dir,z0,z1,hb⟩
    have hs : AmbientIsotopic (curve (toFin m z)) (curve square) := by
      rw [curve_toFin hz.clo]
      exact hzs
    have hself : AmbientIsotopic (cur m z) (curve (toFin m z)) := by
      rw [curve_toFin hz.clo]
      exact ai_refl _
    exact ⟨_,join_mem x.1.property.1 D,ai_trans (join_type D x.1.property.2 hself) hs,
      paired_distance A D⟩
  let f : U × V → W := fun z =>
    ⟨toFin (n+m) (join (ext' z.1.val) (v z.2) (turns (k z)) (i z) m),
      join_mem z.1.property.1 (hD z), ai_trans
        (join_type (hD z) z.1.property.2 (hv z.2).2.2.2.2.2) z.2.property.2, pair z⟩
  let J : U × V → (Fin m × Fin 4 × Fin 4) × W := fun z => ((a z.2,b z.2,k z),f z)
  have hinj : Function.Injective J := by
    intro x y he
    have e₁ : a x.2 = a y.2 := congrArg (fun t => t.1.1) he
    have e₂ : b x.2 = b y.2 := congrArg (fun t => t.1.2.1) he
    have e₃ : k x = k y := congrArg (fun t => t.1.2.2) he
    have ef : (f x).val = (f y).val := congrArg (fun t => t.2.val) he
    have h : ∀ j, j < n + m →
        join (ext' x.1.val) (v x.2) (turns (k x)) (i x) m j =
        join (ext' y.1.val) (v y.2) (turns (k y)) (i y) m j :=
      fun j hj => congrFun ef ⟨j,hj⟩
    have ei := unique_cut (hD x) (hD y) h
    have hi := (hD y).hi
    rw [ei,e₃] at h
    have hw : x.1.val = y.1.val := by
      funext j
      rw [← ext'_lt x.1.val j, ← ext'_lt y.1.val j]
      by_cases hj : j.val ≤ i y
      · have := h j.val (by omega)
        rwa [join_low hj,join_low hj] at this
      · have := h (j.val + m) (by omega)
        rwa [join_high (by omega : i y < j.val),join_high (by omega : i y < j.val)] at this
    have hu : x.2.val = y.2.val := by
      apply recover_shift x.2.property.1 y.2.property.1 (a y.2) (b y.2)
      intro j hj
      have hh := h (i y + 1 + j) (by omega)
      rw [hw,join_mid hj,join_mid hj] at hh
      have hvv := add_left_cancel ((turns (k y)).z.injective (add_left_cancel hh))
      rwa [(hv x.2).1 j,(hv y.2).1 j,e₁,e₂] at hvv
    exact Prod.ext (Subtype.ext hw) (Subtype.ext hu)
  have hh := Nat.card_le_card_of_injective J hinj
  rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_coe_set_eq,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_fin,Fintype.card_fin] at hh
  rw [show m * (4*4) = 16*m by ring] at hh
  exact hh

end KnotProduct

theorem OMA.solution : OMA.R_knotted_polygon_growth_rate_equals_unknot_R2_H2_R1.H1 := by
  intro m hm
  have he : 4 ≤ m ∧ Even m := by
    rcases hm with he | ⟨p,hp⟩
    · exact he
    · have h3 := hp.1
      have h := KnotLB.even_of_poly (KnotLB.poly_of_mem hp)
      refine ⟨?_,h⟩
      obtain ⟨l,hl⟩ := h
      omega
  have hu : 0 < OMA.S_knotted_polygon_growth_rate_equals_unknot.knotCount m
      OMA.S_knotted_polygon_growth_rate_equals_unknot.square := by
    obtain ⟨h4,l,hl⟩ := he
    rw [show m=2*l by omega]
    exact KnotProduct.U_pos (by omega)
  exact ⟨hu,fun n d p => KnotProduct.paired_product n m p⟩

