import OMAReductions.R_mo_196071_R1
import Mathlib

-- Credit: @GusEllerm
/-!
Proof of `mo-196071.R1.H2`: any homeomorphism `e : ↥(Sᶜ) ≃ₜ ↥(Tᶜ)` between complements of finite
sets `S, T ⊆ Sphere₂` extends to a homeomorphism `h : Sphere₂ ≃ₜ Sphere₂`.
Around each puncture `s ∈ S`, small punctured balls `Metric.ball s δ \ {s}` are connected
(via an explicit orthonormal basis `(s, u, w)` of `ℝ³`). Hence the compact decreasing closures
`K n = closure (e '' (Metric.ball s (δ n) \ {s}))` intersect in a nonempty connected subset of
the finite set `T`, which must be a singleton `{φ s}`. Extending `e` by `φ` on `S` yields a
continuous map `h : Sphere₂ → Sphere₂`; applying the same construction to `e.symm` yields a
continuous `h'` with `h' ∘ h = id` and `h ∘ h' = id` on the dense set `Sᶜ` (resp. `Tᶜ`), hence
everywhere on `Sphere₂`.
-/

namespace OMA.P_mo_196071_R1_H2

open OMA.S_mo_196071 Set Metric Filter Topology

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma sphere_norm (x : Sphere₂) : ‖x.val‖ = 1 := by
  rw [← dist_zero_right]
  exact Metric.mem_sphere.mp x.property

private lemma exists_onb_sphere (s : Sphere₂) :
    ∃ u w : E3,
      ‖u‖ = 1 ∧ ‖w‖ = 1 ∧
      inner ℝ s.val u = 0 ∧ inner ℝ s.val w = 0 ∧ inner ℝ u w = 0 ∧
      ∀ x : E3, x = (inner ℝ x s.val) • s.val + (inner ℝ x u) • u + (inner ℝ x w) • w := by
  have hs_norm : ‖s.val‖ = 1 := sphere_norm s
  have hs_sq : (s.val 0) ^ 2 + (s.val 1) ^ 2 + (s.val 2) ^ 2 = 1 := by
    have h1 : ‖s.val‖ ^ 2 = 1 := by rw [hs_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
    exact h1
  let v1 : E3 := WithLp.toLp 2 ![0, -s.val 2, s.val 1]
  let v2 : E3 := WithLp.toLp 2 ![-s.val 2, 0, s.val 0]
  let v3 : E3 := WithLp.toLp 2 ![-s.val 1, s.val 0, 0]
  have hv_orth : ∀ v ∈ ({v1, v2, v3} : Finset E3), inner ℝ s.val v = 0 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;>
    · simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, v1, v2, v3, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
  have hv_ne : ∃ v : E3, v ≠ 0 ∧ inner ℝ s.val v = 0 := by
    by_cases h1 : v1 ≠ 0
    · exact ⟨v1, h1, hv_orth v1 (by simp)⟩
    · by_cases h2 : v2 ≠ 0
      · exact ⟨v2, h2, hv_orth v2 (by simp)⟩
      · refine ⟨v3, ?_, hv_orth v3 (by simp)⟩
        intro h3
        push Not at h1 h2
        have c11 : (v1 : Fin 3 → ℝ) 1 = 0 := congrArg (fun x : E3 => x 1) h1
        have c12 : (v1 : Fin 3 → ℝ) 2 = 0 := congrArg (fun x : E3 => x 2) h1
        have c22 : (v2 : Fin 3 → ℝ) 2 = 0 := congrArg (fun x : E3 => x 2) h2
        simp [v1, v2] at c11 c12 c22
        nlinarith
  obtain ⟨v, hv0, hv_s⟩ := hv_ne
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  obtain ⟨u, hu_eq⟩ : ∃ u : E3, u = (‖v‖⁻¹) • v := ⟨_, rfl⟩
  have hu_norm : ‖u‖ = 1 := by
    rw [hu_eq]
    simp [norm_smul, inv_mul_cancel₀ hvn]
  have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at h1
    exact h1
  have hsu : inner ℝ s.val u = 0 := by
    rw [hu_eq, inner_smul_right, hv_s, mul_zero]
  have hsu_eq : s.val 0 * u 0 + s.val 1 * u 1 + s.val 2 * u 2 = 0 := by
    have h := hsu
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three] at h
    linarith
  obtain ⟨w, hw_eq⟩ : ∃ w : E3, w = WithLp.toLp 2 ![
    s.val 1 * u 2 - s.val 2 * u 1,
    s.val 2 * u 0 - s.val 0 * u 2,
    s.val 0 * u 1 - s.val 1 * u 0] := ⟨_, rfl⟩
  have hw_sq : (w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2 = 1 := by
    have hlag : (s.val 1 * u 2 - s.val 2 * u 1) ^ 2 + (s.val 2 * u 0 - s.val 0 * u 2) ^ 2 +
        (s.val 0 * u 1 - s.val 1 * u 0) ^ 2 +
        (s.val 0 * u 0 + s.val 1 * u 1 + s.val 2 * u 2) ^ 2 =
        ((s.val 0) ^ 2 + (s.val 1) ^ 2 + (s.val 2) ^ 2) *
        ((u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2) := by ring
    rw [hw_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    nlinarith
  have hw_norm : ‖w‖ = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      exact hw_sq
    nlinarith [norm_nonneg w]
  have hsw : inner ℝ s.val w = 0 := by
    rw [hw_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  have huw : inner ℝ u w = 0 := by
    rw [hw_eq]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  refine ⟨u, w, hu_norm, hw_norm, hsu, hsw, huw, fun x => ?_⟩
  have hus : inner ℝ u s.val = 0 := by rw [real_inner_comm]; exact hsu
  have hws : inner ℝ w s.val = 0 := by rw [real_inner_comm]; exact hsw
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  obtain ⟨y, hy_eq⟩ : ∃ y : E3,
      y = x - ((inner ℝ x s.val) • s.val + (inner ℝ x u) • u + (inner ℝ x w) • w) := ⟨_, rfl⟩
  have hy_s : inner ℝ y s.val = 0 := by
    rw [hy_eq, inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hs_norm, hus, hws]
    ring
  have hy_u : inner ℝ y u = 0 := by
    rw [hy_eq, inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, hsu, hwu]
    ring
  have hy_w : inner ℝ y w = 0 := by
    rw [hy_eq, inner_sub_left, inner_add_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hw_norm, hsw, huw]
    ring
  have hy0 : y = 0 := by
    have hs' : y 0 * s.val 0 + y 1 * s.val 1 + y 2 * s.val 2 = 0 := by
      have h := hy_s
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three] at h
      linarith
    have hu' : y 0 * u 0 + y 1 * u 1 + y 2 * u 2 = 0 := by
      have h := hy_u
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three] at h
      linarith
    have hw' : y 0 * (s.val 1 * u 2 - s.val 2 * u 1) +
        y 1 * (s.val 2 * u 0 - s.val 0 * u 2) +
        y 2 * (s.val 0 * u 1 - s.val 1 * u 0) = 0 := by
      have h := hy_w
      rw [hw_eq] at h
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at h
      linarith
    have hdet :
        (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) *
          ((s.val 1 * u 2 - s.val 2 * u 1) ^ 2 + (s.val 2 * u 0 - s.val 0 * u 2) ^ 2 +
            (s.val 0 * u 1 - s.val 1 * u 0) ^ 2) =
        (y 0 * (s.val 1 * u 2 - s.val 2 * u 1) + y 1 * (s.val 2 * u 0 - s.val 0 * u 2) +
          y 2 * (s.val 0 * u 1 - s.val 1 * u 0)) ^ 2 +
        (s.val 0 ^ 2 + s.val 1 ^ 2 + s.val 2 ^ 2) * (y 0 * u 0 + y 1 * u 1 + y 2 * u 2) ^ 2 +
        (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) * (y 0 * s.val 0 + y 1 * s.val 1 + y 2 * s.val 2) ^ 2 -
        2 * (s.val 0 * u 0 + s.val 1 * u 1 + s.val 2 * u 2) *
          (y 0 * s.val 0 + y 1 * s.val 1 + y 2 * s.val 2) *
          (y 0 * u 0 + y 1 * u 1 + y 2 * u 2) := by ring
    have hnorm_w : (s.val 1 * u 2 - s.val 2 * u 1) ^ 2 + (s.val 2 * u 0 - s.val 0 * u 2) ^ 2 +
        (s.val 0 * u 1 - s.val 1 * u 0) ^ 2 = 1 := by
      have h := hw_sq
      rw [hw_eq] at h
      simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using h
    have hysq : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 0 := by
      rw [hnorm_w, hw', hu', hs'] at hdet
      linarith
    have hy00 : y 0 = 0 := by nlinarith only [hysq]
    have hy01 : y 1 = 0 := by nlinarith only [hysq]
    have hy02 : y 2 = 0 := by nlinarith only [hysq]
    ext i
    fin_cases i
    · exact hy00
    · exact hy01
    · exact hy02
  exact sub_eq_zero.mp (hy_eq.symm.trans hy0)

private lemma sphere_mem_ball_sdiff_iff (s : Sphere₂) {δ : ℝ} (hδ0 : 0 < δ) (x : Sphere₂) :
    x ∈ Metric.ball s δ \ {s} ↔ 1 - δ ^ 2 / 2 < inner ℝ x.val s.val ∧ inner ℝ x.val s.val < 1 := by
  have hs_norm : ‖s.val‖ = 1 := sphere_norm s
  have hx_norm : ‖x.val‖ = 1 := sphere_norm x
  have hds : dist x s ^ 2 = 2 - 2 * inner ℝ x.val s.val := by
    change ‖x.val - s.val‖ ^ 2 = 2 - 2 * inner ℝ x.val s.val
    rw [norm_sub_sq_real, hx_norm, hs_norm]
    ring
  constructor
  · rintro ⟨hball, hne⟩
    have hlt : dist x s < δ := Metric.mem_ball.mp hball
    have hpos : 0 < dist x s := dist_pos.mpr hne
    have hsq1 : dist x s ^ 2 < δ ^ 2 := by nlinarith
    have hsq2 : 0 < dist x s ^ 2 := by positivity
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
    · have hsq : dist x s ^ 2 < δ ^ 2 := by linarith
      nlinarith [dist_nonneg (x := x) (y := s)]
    · intro heq
      subst heq
      rw [real_inner_self_eq_norm_sq, hs_norm] at hhi
      linarith

private lemma joined_circle (s : Sphere₂) {u w : E3} {δ a0 t0 bx cx : ℝ}
    (hδ0 : 0 < δ) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hsu : inner ℝ s.val u = 0) (hsw : inner ℝ s.val w = 0) (huw : inner ℝ u w = 0)
    (ha0_sq : a0 ^ 2 = 1 - t0 ^ 2) (ha0_gt : 1 - δ ^ 2 / 2 < a0) (ha0_lt1 : a0 < 1)
    (hbc_unit : bx ^ 2 + cx ^ 2 = 1)
    (x0 x1 : Sphere₂)
    (hx0 : x0.val = a0 • s.val + t0 • u + (0 : ℝ) • w)
    (hx1 : x1.val = a0 • s.val + (t0 * bx) • u + (t0 * cx) • w) :
    JoinedIn (Metric.ball s δ \ {s}) x0 x1 := by
  have hs_norm : ‖s.val‖ = 1 := sphere_norm s
  have hus : inner ℝ u s.val = 0 := by rw [real_inner_comm]; exact hsu
  have hws : inner ℝ w s.val = 0 := by rw [real_inner_comm]; exact hsw
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hnorm_comb : ∀ a b c : ℝ,
      ‖a • s.val + b • u + c • w‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hs_norm, hu, hw, hsu, hsw, huw,
      hus, hws, hwu]
    ring
  let θ : ℝ := Complex.arg (⟨bx, cx⟩ : ℂ)
  have hnorm_z : ‖(⟨bx, cx⟩ : ℂ)‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq, hbc_unit, Real.sqrt_one]
  have hcos_θ : Real.cos θ = bx := by
    have hz_ne : (⟨bx, cx⟩ : ℂ) ≠ 0 := by
      intro hz
      have h0 : ‖(⟨bx, cx⟩ : ℂ)‖ = 0 := by rw [hz, norm_zero]
      linarith
    have h := Complex.cos_arg hz_ne
    simpa [θ, hnorm_z] using h
  have hsin_θ : Real.sin θ = cx := by
    have h := Complex.sin_arg (⟨bx, cx⟩ : ℂ)
    simpa [θ, hnorm_z] using h
  let γ1_vec : ℝ → E3 := fun lam =>
    a0 • s.val + (t0 * Real.cos (lam * θ)) • u + (t0 * Real.sin (lam * θ)) • w
  have hγ1_sph : ∀ lam : ℝ, γ1_vec lam ∈ Metric.sphere (0 : E3) 1 := by
    intro lam
    rw [Metric.mem_sphere, dist_zero_right]
    have h1 : ‖γ1_vec lam‖ ^ 2 = 1 := by
      rw [hnorm_comb]
      have hcs := Real.cos_sq_add_sin_sq (lam * θ)
      have h2 : (t0 * Real.cos (lam * θ)) ^ 2 + (t0 * Real.sin (lam * θ)) ^ 2 =
          t0 ^ 2 * (Real.cos (lam * θ) ^ 2 + Real.sin (lam * θ) ^ 2) := by ring
      rw [add_assoc, h2, hcs, mul_one, ha0_sq]
      ring
    nlinarith [norm_nonneg (γ1_vec lam)]
  have hcont : Continuous (fun t : unitInterval => γ1_vec t.1) := by
    refine Continuous.add (Continuous.add continuous_const ?_) ?_
    · exact (continuous_const.mul
        (Real.continuous_cos.comp (continuous_subtype_val.mul continuous_const))).smul
        continuous_const
    · exact (continuous_const.mul
        (Real.continuous_sin.comp (continuous_subtype_val.mul continuous_const))).smul
        continuous_const
  let γ1 : Path x0 x1 :=
    { toFun := fun t => ⟨γ1_vec t.1, hγ1_sph t.1⟩
      continuous_toFun := hcont.subtype_mk _
      source' := by
        apply Subtype.ext
        rw [hx0]
        simp [γ1_vec]
      target' := by
        apply Subtype.ext
        rw [hx1]
        simp [γ1_vec, hcos_θ, hsin_θ] }
  refine ⟨γ1, fun t => ?_⟩
  rw [sphere_mem_ball_sdiff_iff s hδ0]
  have hin : inner ℝ (γ1 t).val s.val = a0 := by
    change inner ℝ (γ1_vec t.1) s.val = a0
    simp only [γ1_vec, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hs_norm, hus, hws]
    ring
  rw [hin]
  exact ⟨ha0_gt, ha0_lt1⟩

private lemma joined_radial (s : Sphere₂) {u w : E3} {δ a0 t0 a b c r bx cx : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (hsu : inner ℝ s.val u = 0) (hsw : inner ℝ s.val w = 0) (huw : inner ℝ u w = 0)
    (ht0_pos : 0 < t0) (ha0_sq : a0 ^ 2 = 1 - t0 ^ 2)
    (ha0_gt : 1 - δ ^ 2 / 2 < a0) (ha0_lt1 : a0 < 1)
    (ha_lo : 1 - δ ^ 2 / 2 < a) (ha_hi : a < 1)
    (hr_pos : 0 < r) (hr_sq : r ^ 2 = 1 - a ^ 2)
    (hbx : r * bx = b) (hcx : r * cx = c) (hbc_unit : bx ^ 2 + cx ^ 2 = 1)
    (x1 x : Sphere₂)
    (hx1 : x1.val = a0 • s.val + (t0 * bx) • u + (t0 * cx) • w)
    (hx : x.val = a • s.val + b • u + c • w) :
    JoinedIn (Metric.ball s δ \ {s}) x1 x := by
  have hs_norm : ‖s.val‖ = 1 := sphere_norm s
  have hus : inner ℝ u s.val = 0 := by rw [real_inner_comm]; exact hsu
  have hws : inner ℝ w s.val = 0 := by rw [real_inner_comm]; exact hsw
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hnorm_comb : ∀ a' b' c' : ℝ,
      ‖a' • s.val + b' • u + c' • w‖ ^ 2 = a' ^ 2 + b' ^ 2 + c' ^ 2 := by
    intro a' b' c'
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hs_norm, hu, hw, hsu, hsw, huw,
      hus, hws, hwu]
    ring
  let afun : ℝ → ℝ := fun lam => (1 - lam) * a0 + lam * a
  let rfun : ℝ → ℝ := fun lam => Real.sqrt (1 - (afun lam) ^ 2)
  let γ2_vec : ℝ → E3 := fun lam =>
    (afun lam) • s.val + (rfun lam * bx) • u + (rfun lam * cx) • w
  have hafun_bounds : ∀ t : unitInterval, 1 - δ ^ 2 / 2 < afun t.1 ∧ afun t.1 < 1 := by
    intro t
    have ht0 : 0 ≤ t.1 := t.2.1
    have ht1 : t.1 ≤ 1 := t.2.2
    dsimp only [afun]
    constructor
    · by_cases h0 : t.1 = 0
      · rw [h0]; linarith
      · have hpos : 0 < t.1 := lt_of_le_of_ne ht0 (Ne.symm h0)
        have h1 : 0 ≤ (1 - t.1) * (a0 - (1 - δ ^ 2 / 2)) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 < t.1 * (a - (1 - δ ^ 2 / 2)) := mul_pos hpos (by linarith)
        linarith
    · by_cases h0 : t.1 = 0
      · rw [h0]; linarith
      · have hpos : 0 < t.1 := lt_of_le_of_ne ht0 (Ne.symm h0)
        have h1 : 0 ≤ (1 - t.1) * (1 - a0) := mul_nonneg (by linarith) (by linarith)
        have h2 : 0 < t.1 * (1 - a) := mul_pos hpos (by linarith)
        linarith
  have hγ2_sph : ∀ t : unitInterval, γ2_vec t.1 ∈ Metric.sphere (0 : E3) 1 := by
    intro t
    obtain ⟨hlo, hhi⟩ := hafun_bounds t
    have hδ_pos : 0 < 1 - δ ^ 2 / 2 := by nlinarith
    rw [Metric.mem_sphere, dist_zero_right]
    have h1 : ‖γ2_vec t.1‖ ^ 2 = 1 := by
      rw [hnorm_comb]
      have h2 : (rfun t.1 * bx) ^ 2 + (rfun t.1 * cx) ^ 2 =
          (rfun t.1) ^ 2 * (bx ^ 2 + cx ^ 2) := by ring
      have hnn : 0 ≤ 1 - (afun t.1) ^ 2 := by nlinarith
      rw [add_assoc, h2, hbc_unit, mul_one, Real.sq_sqrt hnn]
      ring
    nlinarith [norm_nonneg (γ2_vec t.1)]
  have hcont : Continuous (fun t : unitInterval => γ2_vec t.1) := by
    have haf : Continuous (fun t : unitInterval => afun t.1) :=
      ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)
    have hrf : Continuous (fun t : unitInterval => rfun t.1) :=
      Real.continuous_sqrt.comp (continuous_const.sub (haf.pow 2))
    refine Continuous.add (Continuous.add (haf.smul continuous_const) ?_) ?_
    · exact (hrf.mul continuous_const).smul continuous_const
    · exact (hrf.mul continuous_const).smul continuous_const
  let γ2 : Path x1 x :=
    { toFun := fun t => ⟨γ2_vec t.1, hγ2_sph t⟩
      continuous_toFun := hcont.subtype_mk _
      source' := by
        apply Subtype.ext
        rw [hx1]
        have hrf0 : rfun 0 = t0 := by
          dsimp [rfun, afun]
          simp only [sub_zero, one_mul, zero_mul, add_zero, ha0_sq, sub_sub_cancel]
          exact Real.sqrt_sq ht0_pos.le
        simp [γ2_vec, afun, hrf0]
      target' := by
        apply Subtype.ext
        rw [hx]
        have hrf1 : rfun 1 = r := by
          dsimp [rfun, afun]
          simp only [sub_self, zero_mul, one_mul, zero_add]
          rw [← hr_sq, Real.sqrt_sq hr_pos.le]
        simp [γ2_vec, afun, hrf1, hbx, hcx] }
  refine ⟨γ2, fun t => ?_⟩
  rw [sphere_mem_ball_sdiff_iff s hδ0]
  have hin : inner ℝ (γ2 t).val s.val = afun t.1 := by
    change inner ℝ (γ2_vec t.1) s.val = afun t.1
    simp only [γ2_vec, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hs_norm, hus, hws]
    ring
  rw [hin]
  exact hafun_bounds t

private lemma punctured_ball_isConnected (s : Sphere₂) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    IsConnected (Metric.ball s δ \ {s}) := by
  obtain ⟨u, w, hu, hw, hsu, hsw, huw, hbasis⟩ := exists_onb_sphere s
  have hs_norm : ‖s.val‖ = 1 := sphere_norm s
  have hus : inner ℝ u s.val = 0 := by rw [real_inner_comm]; exact hsu
  have hws : inner ℝ w s.val = 0 := by rw [real_inner_comm]; exact hsw
  have hwu : inner ℝ w u = 0 := by rw [real_inner_comm]; exact huw
  have hnorm_comb : ∀ a b c : ℝ,
      ‖a • s.val + b • u + c • w‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
    intro a b c
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq, hs_norm, hu, hw, hsu, hsw, huw,
      hus, hws, hwu]
    ring
  let t0 : ℝ := δ / 2
  have ht0_pos : 0 < t0 := by positivity
  have ht0_le : t0 ≤ 1 / 2 := by dsimp [t0]; linarith
  let a0 : ℝ := Real.sqrt (1 - t0 ^ 2)
  have ha0_sq : a0 ^ 2 = 1 - t0 ^ 2 := Real.sq_sqrt (by nlinarith)
  have ha0_lt1 : a0 < 1 := by
    have : a0 ^ 2 < 1 ^ 2 := by nlinarith
    nlinarith [Real.sqrt_nonneg (1 - t0 ^ 2)]
  have ha0_gt : 1 - δ ^ 2 / 2 < a0 := by
    have h0 : 0 ≤ 1 - δ ^ 2 / 2 := by nlinarith
    have hsq : (1 - δ ^ 2 / 2) ^ 2 < a0 ^ 2 := by
      rw [ha0_sq]; dsimp [t0]; nlinarith
    nlinarith [Real.sqrt_nonneg (1 - t0 ^ 2)]
  let x0_vec : E3 := a0 • s.val + t0 • u + (0 : ℝ) • w
  have hx0_mem : x0_vec ∈ Metric.sphere (0 : E3) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have h1 : ‖x0_vec‖ ^ 2 = 1 := by rw [hnorm_comb]; linarith [ha0_sq]
    nlinarith [norm_nonneg x0_vec]
  let x0 : Sphere₂ := ⟨x0_vec, hx0_mem⟩
  have hx0_in : x0 ∈ Metric.ball s δ \ {s} := by
    rw [sphere_mem_ball_sdiff_iff s hδ0]
    have hin : inner ℝ x0.val s.val = a0 := by
      change inner ℝ x0_vec s.val = a0
      simp only [x0_vec, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, hs_norm, hus, hws]
      ring
    rw [hin]
    exact ⟨ha0_gt, ha0_lt1⟩
  have hpc : IsPathConnected (Metric.ball s δ \ {s}) := by
    refine ⟨x0, hx0_in, fun x hx => ?_⟩
    obtain ⟨ha_lo, ha_hi⟩ := (sphere_mem_ball_sdiff_iff s hδ0 x).mp hx
    set a := inner ℝ x.val s.val
    set b := inner ℝ x.val u
    set c := inner ℝ x.val w
    have hx_eq : x.val = a • s.val + b • u + c • w := hbasis x.val
    have habc : a ^ 2 + b ^ 2 + c ^ 2 = 1 := by
      have h1 : ‖x.val‖ = 1 := sphere_norm x
      have h2 := hnorm_comb a b c
      rw [← hx_eq, h1] at h2
      linarith
    set r : ℝ := Real.sqrt (b ^ 2 + c ^ 2)
    have hr_sq : r ^ 2 = 1 - a ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      linarith
    have hr_pos : 0 < r := by
      have hδ_pos : 0 < 1 - δ ^ 2 / 2 := by nlinarith
      have h1ma : 0 < 1 - a ^ 2 := by nlinarith
      exact Real.sqrt_pos.mpr (by linarith)
    set bx := b / r
    set cx := c / r
    have hbc_unit : bx ^ 2 + cx ^ 2 = 1 := by
      dsimp [bx, cx]
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity)]
      rw [Real.sq_sqrt (by positivity)]
    let x1_vec : E3 := a0 • s.val + (t0 * bx) • u + (t0 * cx) • w
    have hx1_mem : x1_vec ∈ Metric.sphere (0 : E3) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      have h1 : ‖x1_vec‖ ^ 2 = 1 := by
        rw [hnorm_comb]
        have : (t0 * bx) ^ 2 + (t0 * cx) ^ 2 = t0 ^ 2 * (bx ^ 2 + cx ^ 2) := by ring
        rw [add_assoc, this, hbc_unit, mul_one, ha0_sq]
        ring
      nlinarith [norm_nonneg x1_vec]
    let x1 : Sphere₂ := ⟨x1_vec, hx1_mem⟩
    have hjoin1 := joined_circle s hδ0 hu hw hsu hsw huw ha0_sq ha0_gt ha0_lt1 hbc_unit x0 x1 rfl rfl
    have hjoin2 := joined_radial s hδ0 hδ1 hu hw hsu hsw huw ht0_pos ha0_sq ha0_gt ha0_lt1
      ha_lo ha_hi hr_pos hr_sq (mul_div_cancel₀ b hr_pos.ne') (mul_div_cancel₀ c hr_pos.ne')
      hbc_unit x1 x rfl hx_eq
    exact hjoin1.trans hjoin2
  exact hpc.isConnected

private lemma exists_isolated_radius {S : Set Sphere₂} (hS : S.Finite) (s : Sphere₂) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ x ∈ S, x ≠ s → ε ≤ dist x s := by
  let F := hS.toFinset.erase s
  by_cases hne : F.Nonempty
  · let m := F.inf' hne (fun x => dist x s)
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro x hx
      exact dist_pos.mpr (Finset.mem_erase.mp hx).1
    refine ⟨min 1 m, lt_min zero_lt_one hm_pos, min_le_left _ _, fun x hx hxs => ?_⟩
    have hxF : x ∈ F := Finset.mem_erase.mpr ⟨hxs, hS.mem_toFinset.mpr hx⟩
    exact (min_le_right 1 m).trans (Finset.inf'_le (fun y => dist y s) hxF)
  · refine ⟨1, zero_lt_one, le_rfl, fun x hx hxs => ?_⟩
    exact (hne ⟨x, Finset.mem_erase.mpr ⟨hxs, hS.mem_toFinset.mpr hx⟩⟩).elim

private lemma dense_compl_finite {S : Set Sphere₂} (hS : S.Finite) : Dense (Sᶜ : Set Sphere₂) := by
  rw [Metric.dense_iff]
  intro s r hr
  obtain ⟨ε, hε0, hε1, hε_iso⟩ := exists_isolated_radius hS s
  let δ := min ε (min r 1)
  have hδ0 : 0 < δ := lt_min hε0 (lt_min hr zero_lt_one)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨x, hx⟩ := (punctured_ball_isConnected s hδ0 hδ1).nonempty
  refine ⟨x, ?_, ?_⟩
  · exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx.1).trans_le
      ((min_le_right _ _).trans (min_le_left _ _)))
  · intro hxS
    have hne : x ≠ s := hx.2
    have hle := hε_iso x hxS hne
    have hlt : dist x s < δ := Metric.mem_ball.mp hx.1
    have hδε : δ ≤ ε := min_le_left _ _
    linarith

private lemma exists_unique_limit {S T : Set Sphere₂} (hS : S.Finite) (hT : T.Finite)
    (e : ↥(Sᶜ) ≃ₜ ↥(Tᶜ)) (s : Sphere₂) (hs : s ∈ S) :
    ∃ t ∈ T, ∀ W : Set Sphere₂, IsOpen W → t ∈ W →
      ∃ δ : ℝ, 0 < δ ∧ ∀ x : ↥(Sᶜ), dist (x : Sphere₂) s < δ → (e x : Sphere₂) ∈ W := by
  obtain ⟨ε, hε0, hε1, hε_iso⟩ := exists_isolated_radius hS s
  let δ : ℕ → ℝ := fun n => ε / ((n : ℝ) + 1)
  have hδ_pos : ∀ n, 0 < δ n := fun n => div_pos hε0 (by positivity)
  have hδ_le : ∀ n, δ n ≤ ε := fun n => div_le_self hε0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_le1 : ∀ n, δ n ≤ 1 := fun n => (hδ_le n).trans hε1
  have hδ_anti : ∀ n, δ (n + 1) ≤ δ n := fun n =>
    div_le_div_of_nonneg_left hε0.le (by positivity) (by push_cast; linarith)
  let U : ℕ → Set Sphere₂ := fun n => Metric.ball s (δ n) \ {s}
  have hU_sub : ∀ n, U n ⊆ Sᶜ := by
    intro n x hx hxS
    have hlt : dist x s < δ n := Metric.mem_ball.mp hx.1
    have hge := hε_iso x hxS hx.2
    linarith [hδ_le n]
  let img : ℕ → Set Sphere₂ := fun n =>
    (fun x : ↥(Sᶜ) => (e x : Sphere₂)) '' {x : ↥(Sᶜ) | (x : Sphere₂) ∈ U n}
  let K : ℕ → Set Sphere₂ := fun n => closure (img n)
  have hK_closed : ∀ n, IsClosed (K n) := fun _ => isClosed_closure
  have hK_compact : ∀ n, IsCompact (K n) := fun n => (hK_closed n).isCompact
  have hK_anti : ∀ n, K (n + 1) ⊆ K n := by
    intro n
    apply closure_mono
    apply Set.image_mono
    intro x hx
    exact ⟨Metric.mem_ball.mpr ((Metric.mem_ball.mp hx.1).trans_le (hδ_anti n)), hx.2⟩
  have hK_conn : ∀ n, IsConnected (K n) := by
    intro n
    have hU_conn : IsConnected (U n) := punctured_ball_isConnected s (hδ_pos n) (hδ_le1 n)
    have hpre_conn : IsConnected {x : ↥(Sᶜ) | (x : Sphere₂) ∈ U n} := by
      let j : U n → ↥(Sᶜ) := fun y => ⟨y.1, hU_sub n y.2⟩
      have hj_cont : Continuous j := Continuous.subtype_mk continuous_subtype_val _
      have heq : {x : ↥(Sᶜ) | (x : Sphere₂) ∈ U n} = Set.range j := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_range, j]
        constructor
        · intro hx; exact ⟨⟨x.1, hx⟩, Subtype.ext rfl⟩
        · rintro ⟨⟨y, hy⟩, rfl⟩; exact hy
      rw [heq]
      exact @isConnected_range (U n) ↥(Sᶜ) _ _ (isConnected_iff_connectedSpace.mp hU_conn) j hj_cont
    exact (hpre_conn.image _ (continuous_subtype_val.comp e.continuous).continuousOn).closure
  let L : Set Sphere₂ := ⋂ n, K n
  have hL_nonempty : L.Nonempty :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hK_anti (fun n => (hK_conn n).nonempty) (hK_compact 0) hK_closed
  have hL_sub_T : L ⊆ T := by
    intro y hyL
    by_contra hyT
    have hyTc : y ∈ Tᶜ := hyT
    let x0 : ↥(Sᶜ) := e.symm ⟨y, hyTc⟩
    have hx0_ne : (x0 : Sphere₂) ≠ s := fun heq => x0.2 (heq.symm ▸ hs)
    have hd_pos : 0 < dist (x0 : Sphere₂) s := dist_pos.mpr hx0_ne
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ε / dist (x0 : Sphere₂) s)
    have hδN : δ N < dist (x0 : Sphere₂) s / 2 := by
      have h1 : 2 * ε / dist (x0 : Sphere₂) s < (N : ℝ) + 1 := by linarith
      have h2 : 2 * ε < ((N : ℝ) + 1) * dist (x0 : Sphere₂) s :=
        (div_lt_iff₀ hd_pos).mp h1
      dsimp [δ]
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) + 1)]
      linarith
    let V0 : Set ↥(Tᶜ) := (fun z : ↥(Tᶜ) => (e.symm z : Sphere₂)) ⁻¹'
      Metric.ball (x0 : Sphere₂) (dist (x0 : Sphere₂) s / 2)
    have hV0_open : IsOpen V0 :=
      Metric.isOpen_ball.preimage (continuous_subtype_val.comp e.symm.continuous)
    let W0 : Set Sphere₂ := Subtype.val '' V0
    have hW0_open : IsOpen W0 :=
      hT.isClosed.isOpen_compl.isOpenMap_subtype_val V0 hV0_open
    have hy_W0 : y ∈ W0 := by
      refine ⟨⟨y, hyTc⟩, ?_, rfl⟩
      show dist (e.symm ⟨y, hyTc⟩ : Sphere₂) (x0 : Sphere₂) < dist (x0 : Sphere₂) s / 2
      simp only [x0, dist_self]
      linarith
    have hdisj : Disjoint W0 (img N) := by
      rw [Set.disjoint_left]
      rintro z ⟨⟨z', hz'T⟩, hz'V, rfl⟩ ⟨x, hxU, hzx⟩
      have hzx_sub : e x = ⟨z', hz'T⟩ := Subtype.ext hzx
      have hesymm : e.symm ⟨z', hz'T⟩ = x := by rw [← hzx_sub, e.symm_apply_apply]
      have h1 : dist (x : Sphere₂) (x0 : Sphere₂) < dist (x0 : Sphere₂) s / 2 := by
        simpa [V0, hesymm] using hz'V
      have h2 : dist (x : Sphere₂) s < dist (x0 : Sphere₂) s / 2 :=
        (Metric.mem_ball.mp hxU.1).trans hδN
      have htri := dist_triangle (x0 : Sphere₂) (x : Sphere₂) s
      rw [dist_comm (x0 : Sphere₂) (x : Sphere₂)] at htri
      linarith
    have hy_in_KN : y ∈ K N := Set.mem_iInter.mp hyL N
    have hmeet := mem_closure_iff.mp hy_in_KN W0 hW0_open hy_W0
    obtain ⟨z, hzW, hzi⟩ := hmeet
    exact Set.disjoint_left.mp hdisj hzW hzi
  obtain ⟨t1, ht1L⟩ := hL_nonempty
  have ht1T : t1 ∈ T := hL_sub_T ht1L
  have hL_eq : L = {t1} := by
    apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr ht1L)
    intro t2 ht2L
    by_contra hne
    have hne' : t2 ≠ t1 := hne
    have ht2T : t2 ∈ T := hL_sub_T ht2L
    obtain ⟨r, hr0, _, hr_iso⟩ := exists_isolated_radius hT t1
    let V1 : Set Sphere₂ := Metric.ball t1 (r / 2)
    let V2 : Set Sphere₂ := ⋃ t ∈ T \ {t1}, Metric.ball t (r / 2)
    have hV1_open : IsOpen V1 := Metric.isOpen_ball
    have hV2_open : IsOpen V2 := isOpen_biUnion fun _ _ => Metric.isOpen_ball
    have hV_disj : Disjoint V1 V2 := by
      rw [Set.disjoint_left]
      intro z hz1 hz2
      simp only [V2, Set.mem_iUnion] at hz2
      obtain ⟨t, ⟨htT, htne⟩, hzt⟩ := hz2
      have h1 : dist z t1 < r / 2 := Metric.mem_ball.mp hz1
      have h2 : dist z t < r / 2 := Metric.mem_ball.mp hzt
      have h3 : r ≤ dist t t1 := hr_iso t htT htne
      have htri := dist_triangle t z t1
      rw [dist_comm t z] at htri
      linarith
    have hT_sub : T ⊆ V1 ∪ V2 := by
      intro t ht
      by_cases hteq : t = t1
      · subst hteq
        exact Or.inl (Metric.mem_ball_self (by linarith))
      · exact Or.inr (Set.mem_biUnion ⟨ht, hteq⟩ (Metric.mem_ball_self (by linarith)))
    have hK_sub : ∃ N, K N ⊆ V1 ∪ V2 := by
      by_contra hno
      push Not at hno
      have hne_seq : ∀ n, (K n \ (V1 ∪ V2)).Nonempty := fun n => Set.sdiff_nonempty.mpr (hno n)
      have hcl_seq : ∀ n, IsClosed (K n \ (V1 ∪ V2)) := fun n =>
        (hK_closed n).sdiff (hV1_open.union hV2_open)
      have hanti_seq : ∀ n, K (n + 1) \ (V1 ∪ V2) ⊆ K n \ (V1 ∪ V2) := fun n =>
        Set.sdiff_subset_sdiff_left (hK_anti n)
      obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        (fun n => K n \ (V1 ∪ V2)) hanti_seq hne_seq (hcl_seq 0).isCompact hcl_seq
      have hzL : z ∈ L := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hz n).1
      have hzNot : z ∉ V1 ∪ V2 := (Set.mem_iInter.mp hz 0).2
      exact hzNot (hT_sub (hL_sub_T hzL))
    obtain ⟨N, hKN_sub⟩ := hK_sub
    have ht1_KN : t1 ∈ K N := Set.mem_iInter.mp ht1L N
    have ht2_KN : t2 ∈ K N := Set.mem_iInter.mp ht2L N
    have hmeet1 : (K N ∩ V1).Nonempty := ⟨t1, ht1_KN, Metric.mem_ball_self (by linarith)⟩
    have hmeet2 : (K N ∩ V2).Nonempty :=
      ⟨t2, ht2_KN, Set.mem_biUnion ⟨ht2T, hne'⟩ (Metric.mem_ball_self (by linarith))⟩
    have hne_inter := (hK_conn N).2 V1 V2 hV1_open hV2_open hKN_sub hmeet1 hmeet2
    obtain ⟨z, _, hz1, hz2⟩ := hne_inter
    exact Set.disjoint_left.mp hV_disj hz1 hz2
  refine ⟨t1, ht1T, fun W hW_open ht1W => ?_⟩
  have hK_subW : ∃ N, K N ⊆ W := by
    by_contra hno
    push Not at hno
    have hne_seq : ∀ n, (K n \ W).Nonempty := fun n => Set.sdiff_nonempty.mpr (hno n)
    have hcl_seq : ∀ n, IsClosed (K n \ W) := fun n => (hK_closed n).sdiff hW_open
    have hanti_seq : ∀ n, K (n + 1) \ W ⊆ K n \ W := fun n => Set.sdiff_subset_sdiff_left (hK_anti n)
    obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => K n \ W) hanti_seq hne_seq (hcl_seq 0).isCompact hcl_seq
    have hzL : z ∈ L := Set.mem_iInter.mpr fun n => (Set.mem_iInter.mp hz n).1
    have hzW : z ∉ W := (Set.mem_iInter.mp hz 0).2
    rw [hL_eq, Set.mem_singleton_iff] at hzL
    exact hzW (hzL ▸ ht1W)
  obtain ⟨N, hKN_W⟩ := hK_subW
  refine ⟨δ N, hδ_pos N, fun x hx => ?_⟩
  have hx_ne : (x : Sphere₂) ≠ s := fun heq => x.2 (heq.symm ▸ hs)
  have hxU : (x : Sphere₂) ∈ U N := ⟨Metric.mem_ball.mpr hx, hx_ne⟩
  have he_img : (e x : Sphere₂) ∈ img N := ⟨x, hxU, rfl⟩
  exact hKN_W (subset_closure he_img)

private lemma exists_continuous_ext {S T : Set Sphere₂} (hS : S.Finite) (hT : T.Finite)
    (e : ↥(Sᶜ) ≃ₜ ↥(Tᶜ)) :
    ∃ h : Sphere₂ → Sphere₂, Continuous h ∧ ∀ x : ↥(Sᶜ), h x = (e x : Sphere₂) := by
  classical
  have hex : ∀ s : Sphere₂, ∃ t : Sphere₂,
      (s ∈ S → ∀ W : Set Sphere₂, IsOpen W → t ∈ W →
        ∃ δ : ℝ, 0 < δ ∧ ∀ x : ↥(Sᶜ), dist (x : Sphere₂) s < δ → (e x : Sphere₂) ∈ W) := by
    intro s
    by_cases hs : s ∈ S
    · obtain ⟨t, _, ht⟩ := exists_unique_limit hS hT e s hs
      exact ⟨t, fun _ => ht⟩
    · exact ⟨s, fun h => (hs h).elim⟩
  choose φ hφ using hex
  let h : Sphere₂ → Sphere₂ := fun x =>
    if hx : x ∈ Sᶜ then (e ⟨x, hx⟩ : Sphere₂) else φ x
  have hagree : ∀ x : ↥(Sᶜ), h x = (e x : Sphere₂) := fun x => dif_pos x.2
  refine ⟨h, ?_, hagree⟩
  rw [continuous_iff_continuousAt]
  intro s
  by_cases hs : s ∈ S
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hhs : h s = φ s := dif_neg (fun hc => hc hs)
    obtain ⟨δ, hδ0, hδ⟩ := hφ s hs (Metric.ball (φ s) ε) Metric.isOpen_ball
      (Metric.mem_ball_self hε)
    obtain ⟨ε0, hε0, _, hε0_iso⟩ := exists_isolated_radius hS s
    refine ⟨min δ ε0, lt_min hδ0 hε0, fun x hx => ?_⟩
    rw [hhs]
    by_cases hxs : x = s
    · subst hxs; rw [hhs, dist_self]; exact hε
    · have hxSc : x ∈ Sᶜ := fun hxS => by
        have hge := hε0_iso x hxS hxs
        have hlt : dist x s < ε0 := hx.trans_le (min_le_right _ _)
        linarith
      rw [show h x = (e ⟨x, hxSc⟩ : Sphere₂) from dif_pos hxSc]
      exact Metric.mem_ball.mp (hδ ⟨x, hxSc⟩ (hx.trans_le (min_le_left _ _)))
  · have hsSc : s ∈ Sᶜ := hs
    have hopen : IsOpen (Sᶜ : Set Sphere₂) := hS.isClosed.isOpen_compl
    have hcontOn : ContinuousOn h Sᶜ := by
      have h1 : Continuous (fun x : ↥(Sᶜ) => (e x : Sphere₂)) :=
        continuous_subtype_val.comp e.continuous
      rw [continuousOn_iff_continuous_domRestrict]
      have h2 : Sᶜ.domRestrict h = fun x : ↥(Sᶜ) => (e x : Sphere₂) := by
        funext x; exact hagree x
      rw [h2]
      exact h1
    exact hcontOn.continuousAt (hopen.mem_nhds hsSc)

private lemma h2_proof :
    ∀ S T : Set Sphere₂, S.Finite → T.Finite →
      ∀ e : ↥(Sᶜ) ≃ₜ ↥(Tᶜ), ∃ h : Sphere₂ ≃ₜ Sphere₂,
        ∀ x : ↥(Sᶜ), h x = (e x : Sphere₂) := by
  intro S T hS hT e
  obtain ⟨h, hh_cont, hh_eq⟩ := exists_continuous_ext hS hT e
  obtain ⟨h', hh'_cont, hh'_eq⟩ := exists_continuous_ext hT hS e.symm
  have hleft : ∀ x : Sphere₂, h' (h x) = x := by
    have hfn : h' ∘ h = id := by
      refine Continuous.ext_on (dense_compl_finite hS) (hh'_cont.comp hh_cont) continuous_id ?_
      intro x hx
      change h' (h x) = x
      rw [hh_eq ⟨x, hx⟩, hh'_eq (e ⟨x, hx⟩)]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
    intro x
    exact congrFun hfn x
  have hright : ∀ y : Sphere₂, h (h' y) = y := by
    have hfn : h ∘ h' = id := by
      refine Continuous.ext_on (dense_compl_finite hT) (hh_cont.comp hh'_cont) continuous_id ?_
      intro y hy
      change h (h' y) = y
      rw [hh'_eq ⟨y, hy⟩, hh_eq (e.symm ⟨y, hy⟩)]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
    intro y
    exact congrFun hfn y
  let H : Sphere₂ ≃ₜ Sphere₂ :=
    { toFun := h
      invFun := h'
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hh_cont
      continuous_invFun := hh'_cont }
  exact ⟨H, hh_eq⟩

end OMA.P_mo_196071_R1_H2

theorem OMA.solution : OMA.R_mo_196071_R1.H2 :=
  OMA.P_mo_196071_R1_H2.h2_proof
