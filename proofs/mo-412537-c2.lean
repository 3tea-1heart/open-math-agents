import OMAStatements.S_mo_412537_c2
import Mathlib

namespace OMA.P_mo_412537_c2

open OMA.S_mo_412537_c2


/-- cross product -/
def cr (a b : E3) : E3 := !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

@[simp] lemma cr0 (a b : E3) : cr a b 0 = a 1 * b 2 - a 2 * b 1 := rfl
@[simp] lemma cr1 (a b : E3) : cr a b 1 = a 2 * b 0 - a 0 * b 2 := rfl
@[simp] lemma cr2 (a b : E3) : cr a b 2 = a 0 * b 1 - a 1 * b 0 := rfl

lemma inn (a b : E3) : inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp; ring

lemma ext3 {a b : E3} (h0 : a 0 = b 0) (h1 : a 1 = b 1) (h2 : a 2 = b 2) : a = b := by
  ext i; fin_cases i <;> assumption

lemma nsq (a : E3) : ‖a‖ ^ 2 = a 0 * a 0 + a 1 * a 1 + a 2 * a 2 := by
  rw [← real_inner_self_eq_norm_sq, inn]

lemma unit3 {v : E3} (hv : ‖v‖ = 1) : v 0 * v 0 + v 1 * v 1 + v 2 * v 2 = 1 := by
  rw [← nsq, hv]; norm_num

lemma cr_add (v a b : E3) : cr v (a + b) = cr v a + cr v b := by
  apply ext3 <;> simp <;> ring
lemma cr_smul (v a : E3) (c : ℝ) : cr v (c • a) = c • cr v a := by
  apply ext3 <;> simp <;> ring
lemma cr_self (v : E3) : cr v v = 0 := by
  apply ext3 <;> simp <;> ring
lemma cr_neg (v a : E3) : cr (-v) a = - cr v a := by
  apply ext3 <;> simp <;> ring
lemma inn_cr (v a : E3) : inner ℝ v (cr v a) = 0 := by
  rw [inn]; simp; ring
lemma inn_cr' (v a : E3) : inner ℝ a (cr v a) = 0 := by
  rw [inn]; simp; ring
lemma cr_cr {v : E3} (hv : ‖v‖ = 1) (x : E3) : cr v (cr v x) = (inner ℝ v x : ℝ) • v - x := by
  have h := unit3 hv
  rw [inn]
  apply ext3 <;> simp
  · linear_combination (-x 0) * h
  · linear_combination (-x 1) * h
  · linear_combination (-x 2) * h

/-- rotation about `v` by the angle `t` -/
noncomputable def rot (v : E3) (t : ℝ) (x : E3) : E3 :=
  Real.cos t • x + Real.sin t • cr v x + ((1 - Real.cos t) * inner ℝ v x) • v

lemma rot_zero (v x : E3) : rot v 0 x = x := by simp [rot]

lemma rot_lin (v : E3) (t : ℝ) (a b : ℝ) (x y : E3) :
    rot v t (a • x + b • y) = a • rot v t x + b • rot v t y := by
  simp only [rot, cr_add, cr_smul, inner_add_right, inner_smul_right]
  module

lemma inn_self {v : E3} (hv : ‖v‖ = 1) : inner ℝ v v = (1:ℝ) := by
  rw [real_inner_self_eq_norm_sq, hv]; norm_num

lemma rot_self {v : E3} (hv : ‖v‖ = 1) (t : ℝ) : rot v t v = v := by
  simp only [rot, cr_self, inn_self hv]; module

lemma rot_rot {v : E3} (hv : ‖v‖ = 1) (a b : ℝ) (x : E3) :
    rot v a (rot v b x) = rot v (a + b) x := by
  simp only [rot, cr_add, cr_smul, inner_add_right, inner_smul_right, cr_cr hv, cr_self, inn_cr,
    inn_self hv, Real.cos_add, Real.sin_add]
  module

lemma rot_neg (v : E3) (t : ℝ) (x : E3) : rot (-v) (-t) x = rot v t x := by
  simp only [rot, cr_neg, Real.cos_neg, Real.sin_neg, inner_neg_left]
  module

lemma rot_congr (v : E3) {s t : ℝ} (hc : Real.cos s = Real.cos t) (hs : Real.sin s = Real.sin t)
    (x : E3) : rot v s x = rot v t x := by
  simp only [rot, hc, hs]

lemma cr_rot (v : E3) (t : ℝ) (x : E3) : cr v (rot v t x) = rot v t (cr v x) := by
  simp only [rot, cr_add, cr_smul, cr_self, inn_cr]
  module

lemma cr_cont : Continuous fun p : E3 × E3 => cr p.1 p.2 := by
  unfold cr
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma rot_cont (x : E3) : Continuous fun p : E3 × ℝ => rot p.1 p.2 x := by
  have h : Continuous fun p : E3 × ℝ => cr p.1 x :=
    cr_cont.comp (continuous_fst.prodMk continuous_const)
  unfold rot
  fun_prop

/-- completeness of the orthogonal frame `a, v × a, v` -/
lemma frame {v a : E3} (hv : ‖v‖ = 1) (ha : inner ℝ v a = (0:ℝ)) (y : E3) :
    (inner ℝ a a : ℝ) • y = (inner ℝ a y : ℝ) • a + (inner ℝ (cr v a) y : ℝ) • cr v a
      + ((inner ℝ a a : ℝ) * inner ℝ v y) • v := by
  have h := unit3 hv
  simp only [inn] at *
  apply ext3 <;> simp
  · linear_combination (-(a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * y 0 + (a 0 * y 0 + a 1 * y 1 + a 2 * y 2) * a 0) * h +
      ((v 0 * a 0 + v 1 * a 1 + v 2 * a 2) * y 0 - (v 0 * y 0 + v 1 * y 1 + v 2 * y 2) * a 0 - (a 0 * y 0 + a 1 * y 1 + a 2 * y 2) * v 0) * ha
  · linear_combination (-(a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * y 1 + (a 0 * y 0 + a 1 * y 1 + a 2 * y 2) * a 1) * h +
      ((v 0 * a 0 + v 1 * a 1 + v 2 * a 2) * y 1 - (v 0 * y 0 + v 1 * y 1 + v 2 * y 2) * a 1 - (a 0 * y 0 + a 1 * y 1 + a 2 * y 2) * v 1) * ha
  · linear_combination (-(a 0 * a 0 + a 1 * a 1 + a 2 * a 2) * y 2 + (a 0 * y 0 + a 1 * y 1 + a 2 * y 2) * a 2) * h +
      ((v 0 * a 0 + v 1 * a 1 + v 2 * a 2) * y 2 - (v 0 * y 0 + v 1 * y 1 + v 2 * y 2) * a 2 - (a 0 * y 0 + a 1 * y 1 + a 2 * y 2) * v 2) * ha

lemma exists_angle {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ Real.cos t = c ∧ Real.sin t = s := by
  have h1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have h2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have h3 : √(1 - c ^ 2) = |s| := by
    rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
  rcases le_total 0 s with hs | hs
  · exact ⟨Real.arccos c, Real.arccos_nonneg _, Real.cos_arccos h1 h2, by
      rw [Real.sin_arccos, h3, abs_of_nonneg hs]⟩
  · refine ⟨2 * Real.pi - Real.arccos c, ?_, ?_, ?_⟩
    · linarith [Real.arccos_le_pi c, Real.pi_pos]
    · rw [Real.cos_two_pi_sub, Real.cos_arccos h1 h2]
    · rw [Real.sin_two_pi_sub, Real.sin_arccos, h3, abs_of_nonpos hs]; ring

lemma circle {v x y : E3} (hv : ‖v‖ = 1) (hn : ‖y‖ = ‖x‖)
    (hi : (inner ℝ v y : ℝ) = inner ℝ v x) : ∃ t : ℝ, 0 ≤ t ∧ y = rot v t x := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, inner ℝ v x = d := ⟨_, rfl⟩
  rw [hd] at hi
  obtain ⟨a, hax⟩ : ∃ a, x = a + d • v := ⟨x - d • v, by module⟩
  obtain ⟨b, hby⟩ : ∃ b, y = b + d • v := ⟨y - d • v, by module⟩
  have hva : inner ℝ v a = (0:ℝ) := by
    rw [hax, inner_add_right, inner_smul_right, inn_self hv] at hd; linarith
  have hvb : inner ℝ v b = (0:ℝ) := by
    rw [hby, inner_add_right, inner_smul_right, inn_self hv] at hi; linarith
  have hab : (inner ℝ b b : ℝ) = inner ℝ a a := by
    have h1 : (inner ℝ y y : ℝ) = inner ℝ x x := by
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hn]
    rw [hax, hby] at h1
    simp only [inner_add_right, inner_add_left, inner_smul_right, inner_smul_left, hva, hvb,
      real_inner_comm v a, real_inner_comm v b] at h1
    simpa using h1
  by_cases h0 : (inner ℝ a a : ℝ) = 0
  · have ha0 : a = 0 := inner_self_eq_zero.mp h0
    have hb0 : b = 0 := inner_self_eq_zero.mp (hab.trans h0)
    exact ⟨0, le_rfl, by rw [rot_zero, hax, hby, ha0, hb0]⟩
  · have hf := frame hv hva b
    rw [hvb] at hf
    obtain ⟨r, hr⟩ : ∃ r : ℝ, inner ℝ a a = r := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ r : ℝ, inner ℝ a b = r := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ r : ℝ, inner ℝ (cr v a) b = r := ⟨_, rfl⟩
    rw [hr, hp, hq] at hf
    rw [hr] at h0 hab
    have hs : r * r = p * p + q * q := by
      have := congrArg (fun z => (inner ℝ z b : ℝ)) hf
      simp only [inner_add_left, inner_smul_left, hab, hp, hq] at this
      simpa using this
    have hb : b = (p / r) • a + (q / r) • cr v a := by
      have : b = r⁻¹ • (r • b) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
      rw [this, hf]; module
    obtain ⟨t, ht, hc, hs'⟩ := exists_angle (c := p / r) (s := q / r) (by field_simp; linarith)
    refine ⟨t, ht, ?_⟩
    have h1 : rot v t a = b := by rw [rot, hc, hs', hva, ← sub_eq_zero, hb]; module
    have h2 := rot_lin v t 1 d a v
    rw [one_smul, one_smul, rot_self hv, h1] at h2
    rw [hax, h2, hby]


lemma mul_app (A B : O3) (x : E3) : (A * B) x = A (B x) := rfl
lemma inv_app (A : O3) (x : E3) : A⁻¹ (A x) = x := A.symm_apply_apply x
lemma app_inv (A : O3) (x : E3) : A (A⁻¹ x) = x := A.apply_symm_apply x

lemma exists_fixed (C : O3) {η : ℝ} (hη : η < 2) (h : ∀ x, ‖C x - x‖ ≤ η * ‖x‖) :
    ∃ v : E3, ‖v‖ = 1 ∧ C v = v := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := fun i j => C (EuclideanSpace.single j 1) i with hM
  have hC : ∀ x : E3, ∀ i, C x i = (M.mulVec x) i := by
    intro x i
    have hx : x = x 0 • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1
        + x 2 • (EuclideanSpace.single 2 1 : E3) := by
      apply ext3 <;> simp
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM]
    simp
    ring
  have hMM : M.transpose * M = 1 := by
    ext i j
    have h1 : (inner ℝ (C (EuclideanSpace.single i 1)) (C (EuclideanSpace.single j 1)) : ℝ)
      = inner ℝ (EuclideanSpace.single i 1 : E3) (EuclideanSpace.single j 1) := C.inner_map_map _ _
    rw [inn] at h1
    have hMe : ∀ i j, M i j = C (EuclideanSpace.single j 1) i := fun _ _ => rfl
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply, hMe]
    rw [h1]
    fin_cases i <;> fin_cases j <;> simp [inn]
  have hMM' : M * M.transpose = 1 := mul_eq_one_comm.mp hMM
  have hd : M.det = 1 ∨ M.det = -1 := by
    have := congrArg Matrix.det hMM
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
    exact mul_self_eq_one_iff.mp this
  have key : ∀ s : ℝ, M.det = s → s * s = 1 → ∃ v : E3, v ≠ 0 ∧ C v = s • v := by
    intro s hs hss
    have h0 : (M - s • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 0 := by
      have e1 : M - s • (1 : Matrix (Fin 3) (Fin 3) ℝ)
          = M * ((-s) • (M - s • (1 : Matrix (Fin 3) (Fin 3) ℝ))).transpose := by
        rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_smul,
          Matrix.transpose_one, Matrix.mul_smul, Matrix.mul_sub, hMM', Matrix.mul_smul, mul_one,
          smul_sub, smul_smul]
        have : -s * s = -1 := by linarith
        rw [this]; module
      have e2 := congrArg Matrix.det e1
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul, hs, Fintype.card_fin] at e2
      have : s * (-s) ^ 3 = -1 := by
        have : s * (-s) ^ 3 = - ((s * s) * (s * s)) := by ring
        rw [this, hss]; norm_num
      rw [← mul_assoc, this] at e2
      linarith
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    refine ⟨WithLp.toLp 2 v, ?_, ?_⟩
    · intro h; apply hv
      have := congrArg WithLp.ofLp h
      simpa using this
    · ext i
      have := congrFun hv0 i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
      rw [hC]
      simp at this ⊢
      linarith
  have norml : ∀ v : E3, v ≠ 0 → C v = v → ∃ v : E3, ‖v‖ = 1 ∧ C v = v := by
    intro v hv h1
    refine ⟨‖v‖⁻¹ • v, ?_, by rw [map_smul, h1]⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  rcases hd with hd | hd
  · obtain ⟨v, hv, h1⟩ := key 1 hd (by norm_num)
    exact norml v hv (by simpa using h1)
  · obtain ⟨v, hv, h1⟩ := key (-1) hd (by norm_num)
    exfalso
    have h2 := h v
    have h3 : C v - v = (-2 : ℝ) • v := by rw [h1]; module
    rw [h3, norm_smul] at h2
    have : 0 < ‖v‖ := norm_pos_iff.mpr hv
    norm_num at h2
    nlinarith

lemma exists_perp (v : E3) : ∃ u : E3, ‖u‖ = 1 ∧ inner ℝ v u = (0:ℝ) := by
  obtain ⟨z, hz, h⟩ : ∃ z : E3, z ≠ 0 ∧ inner ℝ v z = (0:ℝ) := by
    by_cases h : v 0 = 0 ∧ v 1 = 0
    · refine ⟨!₂[1, 0, 0], ?_, ?_⟩
      · intro h; simpa using congrArg (fun z : E3 => z 0) h
      · rw [inn]; simp [h.1]
    · refine ⟨!₂[-v 1, v 0, 0], ?_, ?_⟩
      · intro h'; apply h
        have h0 := congrArg (fun z : E3 => z 0) h'
        have h1 := congrArg (fun z : E3 => z 1) h'
        simp at h0 h1
        exact ⟨h1, h0⟩
      · rw [inn]; simp; ring
  refine ⟨‖z‖⁻¹ • z, ?_, by rw [inner_smul_right, h, mul_zero]⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

lemma near_inner (C : O3) {η : ℝ} (h : ∀ x, ‖C x - x‖ ≤ η * ‖x‖) {x : E3} (hx : ‖x‖ = 1) :
    1 - η ≤ inner ℝ x (C x) := by
  have h1 : (inner ℝ x (C x) : ℝ) = 1 + inner ℝ x (C x - x) := by
    rw [inner_sub_right, inn_self hx]; ring
  have h2 := abs_real_inner_le_norm x (C x - x)
  have h3 := h x
  rw [hx] at h2 h3
  have := neg_abs_le (inner ℝ x (C x - x) : ℝ)
  linarith

lemma rodrigues (C : O3) {η : ℝ} (hη : η < 1) (h : ∀ x, ‖C x - x‖ ≤ η * ‖x‖) :
    ∃ (v : E3) (c : ℝ), ‖v‖ = 1 ∧ 1 - η ≤ c ∧ c ≤ 1 ∧ ∀ x, C x = rot v (Real.arccos c) x := by
  obtain ⟨v, hv, hCv⟩ := exists_fixed C (by linarith) h
  obtain ⟨u, hu, hvu⟩ := exists_perp v
  have hCi : ∀ x, (inner ℝ v (C x) : ℝ) = inner ℝ v x := by
    intro x
    conv_lhs => rw [← hCv]
    exact C.inner_map_map _ _
  obtain ⟨t, -, ht⟩ := circle hv (C.norm_map u) (hCi u)
  have huu := inn_self hu
  have hvv := inn_self hv
  set w := cr v u with hw
  have hvw : inner ℝ v w = (0:ℝ) := inn_cr v u
  have huw : inner ℝ u w = (0:ℝ) := inn_cr' v u
  have hww : inner ℝ w w = (1:ℝ) := by
    have := congrArg (fun z => (inner ℝ z w : ℝ)) (cr_cr hv u)
    have h1 := frame hv hvu w
    rw [huu, huw, hvw] at h1
    have h2 := congrArg (fun z => (inner ℝ u (cr v z) : ℝ)) h1
    simp only [one_smul, zero_smul, mul_zero, zero_add, add_zero, cr_smul, inner_smul_right] at h2
    have h3 : (inner ℝ u (cr v w) : ℝ) = -1 := by
      rw [hw, cr_cr hv, inner_sub_right, inner_smul_right, huu, hvu]; norm_num
    rw [h3] at h2
    linarith
  have hw1 : ‖w‖ = 1 := by
    have := real_inner_self_eq_norm_sq w
    rw [hww] at this
    nlinarith [norm_nonneg w]
  have hcu : (inner ℝ u (C u) : ℝ) = Real.cos t := by
    rw [ht, rot, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, huu, inn_cr', real_inner_comm v u, hvu]; ring
  have hrw : cr v (C u) = rot v t w := by rw [ht, cr_rot]
  have hcw : (inner ℝ w (rot v t w) : ℝ) = Real.cos t := by
    rw [rot, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, hww, inn_cr', real_inner_comm v w, hvw]; ring
  -- C w is a multiple of `v × C u`
  have hCw : ∃ q : ℝ, C w = q • rot v t w := by
    have h1 := frame hv ((hCi u).trans hvu) (C w)
    rw [C.inner_map_map, C.inner_map_map, huu, huw, hCi, hvw, hrw] at h1
    refine ⟨_, by simpa using h1⟩
  obtain ⟨q, hq⟩ := hCw
  have hc1 := near_inner C h hu
  rw [hcu] at hc1
  have hc2 := near_inner C h hw1
  rw [hq, inner_smul_right, hcw] at hc2
  have hqq : q * q = 1 := by
    have h1 : (inner ℝ (C w) (C w) : ℝ) = 1 := by rw [C.inner_map_map, hww]
    have h2 : ‖rot v t w‖ = 1 := by
      rw [← hrw]
      have h1 := frame hv ((hCi u).trans hvu) (cr v (C u))
      have h3 := congrArg (fun z => (inner ℝ (C w) z : ℝ)) h1
      have h4 : (inner ℝ (cr v (C u)) (cr v (C u)) : ℝ) = 1 := by
        have a1 := unit3 hv
        have a2 := (hCi u).trans hvu
        have a3 : (inner ℝ (C u) (C u) : ℝ) = 1 := by rw [C.inner_map_map, huu]
        generalize C u = z at *
        rw [inn] at a2 a3 ⊢
        simp
        linear_combination (z 0 * z 0 + z 1 * z 1 + z 2 * z 2) * a1 + a3 -
          (v 0 * z 0 + v 1 * z 1 + v 2 * z 2) * a2
      have := real_inner_self_eq_norm_sq (cr v (C u))
      rw [h4] at this
      nlinarith [norm_nonneg (cr v (C u))]
    rw [hq, inner_smul_left, inner_smul_right, inn_self h2] at h1
    simpa using h1
  have hq1 : q = 1 := by
    rcases mul_self_eq_one_iff.mp hqq with h | h
    · exact h
    · rw [h] at hc2; linarith
  rw [hq1, one_smul] at hq
  have hall : ∀ x, C x = rot v t x := by
    intro x
    have h1 := frame hv hvu x
    rw [huu, one_smul, one_mul, ← hw] at h1
    have e1 : C x = (inner ℝ u x : ℝ) • rot v t u + (inner ℝ w x : ℝ) • rot v t w
        + (inner ℝ v x : ℝ) • v := by
      conv_lhs => rw [h1]
      simp only [map_add, map_smul, hCv, hq, ht]
    have e2 : rot v t x = (inner ℝ u x : ℝ) • rot v t u + (inner ℝ w x : ℝ) • rot v t w
        + (inner ℝ v x : ℝ) • v := by
      conv_lhs => rw [h1]
      have := rot_lin v t 1 (inner ℝ v x) ((inner ℝ u x : ℝ) • u + (inner ℝ w x : ℝ) • w) v
      rw [one_smul, one_smul, rot_lin, rot_self hv] at this
      exact this
    rw [e1, e2]
  have hcos : Real.cos (Real.arccos (Real.cos t)) = Real.cos t :=
    Real.cos_arccos (Real.neg_one_le_cos t) (Real.cos_le_one t)
  have hsin : Real.sin (Real.arccos (Real.cos t)) = |Real.sin t| := by
    rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]; congr 1
    linarith [Real.sin_sq_add_cos_sq t]
  rcases le_total 0 (Real.sin t) with hs | hs
  · refine ⟨v, Real.cos t, hv, hc1, Real.cos_le_one t, fun x => ?_⟩
    rw [hall, rot_congr v hcos (by rw [hsin, abs_of_nonneg hs])]
  · refine ⟨-v, Real.cos t, by rw [norm_neg, hv], hc1, Real.cos_le_one t, fun x => ?_⟩
    rw [hall, ← rot_neg]
    apply (rot_congr (-v) _ _ x)
    · rw [hcos, Real.cos_neg]
    · rw [hsin, abs_of_nonpos hs, Real.sin_neg]

lemma small_elt (G : Subgroup O3) (hinf : (G : Set O3).Infinite) {η : ℝ} (hη : 0 < η) :
    ∃ C ∈ G, C ≠ 1 ∧ ∀ x, ‖C x - x‖ ≤ η * ‖x‖ := by
  let φ : O3 → (E3 →L[ℝ] E3) := fun A => (A.toContinuousLinearEquiv : E3 →L[ℝ] E3)
  have hφ : ∀ A x, φ A x = A x := fun _ _ => rfl
  have htb : TotallyBounded (Metric.closedBall (0 : E3 →L[ℝ] E3) 1) :=
    (isCompact_closedBall _ _).totallyBounded
  obtain ⟨t, htf, ht⟩ := Metric.totallyBounded_iff.mp htb (η / 2) (by linarith)
  have hmem : ∀ A : O3, ∃ y ∈ t, dist (φ A) y < η / 2 := by
    intro A
    have : φ A ∈ Metric.closedBall (0 : E3 →L[ℝ] E3) 1 := by
      rw [mem_closedBall_zero_iff]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
        rw [hφ, A.norm_map, one_mul])
    simpa using ht this
  choose f hf hfd using hmem
  obtain ⟨A, hA, B, hB, hne, hAB⟩ :=
    hinf.exists_ne_map_eq_of_mapsTo (fun A _ => hf A) htf
  refine ⟨B⁻¹ * A, G.mul_mem (G.inv_mem hB) hA, ?_, ?_⟩
  · intro h; exact hne (inv_mul_eq_one.mp h).symm
  · intro x
    have h1 : ‖(B⁻¹ * A) x - x‖ = ‖A x - B x‖ := by
      rw [← B.norm_map, map_sub, mul_app, app_inv]
    rw [h1, ← hφ A, ← hφ B, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    gcongr
    rw [← dist_eq_norm]
    have := dist_triangle_right (φ A) (φ B) (f A)
    have h2 := hfd A
    have h3 := hfd B
    rw [← hAB] at h3
    linarith

lemma pow_app {C : O3} {v : E3} {t : ℝ} (hv : ‖v‖ = 1) (h : ∀ x, C x = rot v t x) {K : Set E3}
    (hK : ∀ x ∈ K, C x ∈ K) (m : ℕ) : ∀ x ∈ K, rot v (m * t) x ∈ K := by
  induction m with
  | zero => intro x hx; simpa [rot_zero] using hx
  | succ m ih =>
    intro x hx
    have := hK _ (ih x hx)
    rw [h, rot_rot hv] at this
    convert this using 2
    push_cast; ring

open Filter Topology in
lemma axis (G : Subgroup O3) (hinf : (G : Set O3).Infinite) {K : Set E3} (hc : IsClosed K)
    (hK : ∀ A ∈ G, ∀ x ∈ K, A x ∈ K) :
    ∃ v : E3, ‖v‖ = 1 ∧ ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K, rot v t x ∈ K := by
  have h1 : ∀ n : ℕ, ∃ (C : O3) (v : E3) (c : ℝ), C ∈ G ∧ C ≠ 1 ∧ ‖v‖ = 1 ∧
      1 - 1 / ((n : ℝ) + 2) ≤ c ∧ c ≤ 1 ∧ ∀ x, C x = rot v (Real.arccos c) x := by
    intro n
    have hn : (0:ℝ) ≤ n := n.cast_nonneg
    obtain ⟨C, hC, hne, h⟩ := small_elt G hinf (η := 1 / ((n : ℝ) + 2)) (by positivity)
    obtain ⟨v, c, h2, h3, h4, h5⟩ := rodrigues C (by rw [div_lt_one (by linarith)]; linarith) h
    exact ⟨C, v, c, hC, hne, h2, h3, h4, h5⟩
  choose C v c hC hne hv hc1 hc2 hr using h1
  have hclim : Tendsto c atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => 1 - 1 / ((n : ℝ) + 2))
      (h := fun _ => (1:ℝ)) ?_ tendsto_const_nhds hc1 hc2
    have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
      simpa only [one_div, Pi.inv_def] using h2.inv_tendsto_atTop
    simpa using this.const_sub 1
  have hθ : Tendsto (fun n => Real.arccos (c n)) atTop (𝓝 0) := by
    have := (Real.continuous_arccos.tendsto 1).comp hclim
    rwa [Real.arccos_one] at this
  have hpos : ∀ n, 0 < Real.arccos (c n) := by
    intro n
    refine lt_of_le_of_ne (Real.arccos_nonneg _) (fun h => hne n ?_)
    ext1 x
    rw [hr n x, ← h, rot_zero]; rfl
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E3) 1).tendsto_subseq
    (x := v) (fun n => by simp [hv n])
  refine ⟨w, by simpa using hw, fun t ht x hx => ?_⟩
  have hθ' := hθ.comp hφ.tendsto_atTop
  have hm : Tendsto (fun n => (⌊t / Real.arccos (c (φ n))⌋₊ : ℝ) * Real.arccos (c (φ n)))
      atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => t - Real.arccos (c (φ n)))
      (h := fun _ => t) ?_ tendsto_const_nhds ?_ ?_
    · simpa using hθ'.const_sub t
    · intro n
      have h2 := Nat.lt_floor_add_one (t / Real.arccos (c (φ n)))
      rw [div_lt_iff₀ (hpos _)] at h2
      simp only
      linarith
    · intro n
      have h2 := Nat.floor_le (div_nonneg ht (hpos (φ n)).le)
      rwa [le_div_iff₀ (hpos _)] at h2
  have hl := ((rot_cont x).tendsto (w, t)).comp (hlim.prodMk_nhds hm)
  refine hc.mem_of_tendsto hl (Eventually.of_forall fun n => ?_)
  exact pow_app (hv _) (hr (φ n)) (hK _ (hC _)) _ x hx

lemma stab_le (G : Subgroup O3) (hinf : (G : Set O3).Infinite) {K : Set E3} (hc : IsClosed K)
    (hK : ∀ A : O3, A '' K = K ↔ A ∈ G) :
    ∃ v : E3, ‖v‖ = 1 ∧ ∀ A : O3, A v = v → A ∈ G := by
  obtain ⟨v, hv, h⟩ := axis G hinf hc (fun A hA x hx => by
    rw [← (hK A).mpr hA]; exact Set.mem_image_of_mem _ hx)
  have key : ∀ A : O3, A v = v → ∀ x ∈ K, A x ∈ K := by
    intro A hA x hx
    obtain ⟨t, ht, e⟩ := circle hv (A.norm_map x) (show (inner ℝ v (A x) : ℝ) = inner ℝ v x by
      conv_lhs => rw [← hA]
      exact A.inner_map_map _ _)
    rw [e]; exact h t ht x hx
  refine ⟨v, hv, fun A hA => (hK A).mp ?_⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩; exact key A hA x hx
  · intro x hx
    refine ⟨A⁻¹ x, key A⁻¹ ?_ x hx, app_inv A x⟩
    conv_lhs => rw [← hA]
    exact inv_app A v

lemma refl_lemma {a x y : E3} (h : ‖x‖ = ‖y‖) (ha : (inner ℝ a x : ℝ) = inner ℝ a y) :
    ∃ T : O3, T a = a ∧ T x = y := by
  refine ⟨(Submodule.span ℝ {x - y})ᗮ.reflection, ?_, Submodule.reflection_sub h⟩
  rw [Submodule.reflection_eq_self_iff, Submodule.mem_orthogonal_singleton_iff_inner_left,
    inner_sub_right, ha, sub_self]

lemma exists_mid {u v : E3} {h : ℝ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hne : u ≠ v)
    (hlt : 2 * h ^ 2 - 1 < inner ℝ u v) :
    ∃ w : E3, ‖w‖ = 1 ∧ (inner ℝ w v : ℝ) = h ∧ (inner ℝ w u : ℝ) = h := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, inner ℝ u v = c := ⟨_, rfl⟩
  rw [hc] at hlt
  have hc1 : c < 1 := by
    rw [← hc]
    refine lt_of_le_of_ne ?_ (fun h => hne ?_)
    · have := real_inner_le_norm u v
      rwa [hu, hv, one_mul] at this
    · exact (inner_eq_one_iff_of_norm_eq_one hu hv).mp h
  have hc0 : 0 < 1 + c := by nlinarith [sq_nonneg h]
  have hd : 0 < 1 - c ^ 2 := by nlinarith
  have hb : 0 ≤ (1 - 2 * h ^ 2 / (1 + c)) / (1 - c ^ 2) := by
    apply div_nonneg _ hd.le
    rw [sub_nonneg, div_le_one hc0]; linarith
  obtain ⟨b, hb2⟩ : ∃ b : ℝ, b ^ 2 = (1 - 2 * h ^ 2 / (1 + c)) / (1 - c ^ 2) :=
    ⟨_, Real.sq_sqrt hb⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = h / (1 + c) := ⟨_, rfl⟩
  have hk1 : k * (1 + c) = h := by rw [hk]; field_simp
  have hbk : b ^ 2 * (1 - c ^ 2) = 1 - 2 * k ^ 2 * (1 + c) := by
    rw [hb2, hk]; field_simp
  have hu' := unit3 hu
  have hv' := unit3 hv
  rw [inn] at hc
  refine ⟨k • (u + v) + b • cr u v, ?_, ?_, ?_⟩
  · have : ‖k • (u + v) + b • cr u v‖ ^ 2 = 1 := by
      rw [nsq]; simp
      have hcr : (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2
          + (u 0 * v 1 - u 1 * v 0) ^ 2 = 1 - c ^ 2 := by
        have e : (u 1 * v 2 - u 2 * v 1) ^ 2 + (u 2 * v 0 - u 0 * v 2) ^ 2
          + (u 0 * v 1 - u 1 * v 0) ^ 2 = (u 0 * u 0 + u 1 * u 1 + u 2 * u 2) *
            (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) - (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) ^ 2 := by ring
        rw [e, hu', hv', hc]; ring
      linear_combination b ^ 2 * hcr + hbk + k ^ 2 * hu' + k ^ 2 * hv' + 2 * k ^ 2 * hc
    nlinarith [norm_nonneg (k • (u + v) + b • cr u v)]
  · rw [inn]; simp
    linear_combination k * hc + k * hv' + hk1
  · rw [inn]; simp
    linear_combination k * hc + k * hu' + hk1

lemma trans_step (G : Subgroup O3) {v : E3} (hv : ‖v‖ = 1) (hs : ∀ A : O3, A v = v → A ∈ G)
    {B : O3} (hB : B ∈ G) {u : E3} (hu : ‖u‖ = 1)
    (hlt : 2 * (inner ℝ (B v) v : ℝ) ^ 2 - 1 < inner ℝ u v) : ∃ D ∈ G, D v = u := by
  by_cases hne : u = v
  · exact ⟨1, G.one_mem, hne.symm⟩
  obtain ⟨w, hw, h1, h2⟩ := exists_mid hu hv hne hlt
  obtain ⟨T, hT1, hT2⟩ := refl_lemma (a := v) (x := B v) (y := w) (by rw [B.norm_map, hv, hw])
    (by rw [real_inner_comm, real_inner_comm w v, h1])
  obtain ⟨S, hS1, hS2⟩ := refl_lemma (a := w) (x := v) (y := u) (by rw [hu, hv]) (by rw [h1, h2])
  have hTG := hs T hT1
  set C := T * B with hC
  have hCG : C ∈ G := G.mul_mem hTG hB
  have hCv : C v = w := by rw [hC, mul_app, hT2]
  refine ⟨S, ?_, hS2⟩
  have h3 : C⁻¹ * S * C ∈ G := by
    apply hs
    rw [mul_app, mul_app, hCv, hS1, ← hCv, inv_app]
  have h4 := G.mul_mem (G.mul_mem hCG h3) (G.inv_mem hCG)
  have h5 : C * (C⁻¹ * S * C) * C⁻¹ = S := by group
  rwa [h5] at h4

lemma transitive (G : Subgroup O3) {v : E3} (hv : ‖v‖ = 1) (hs : ∀ A : O3, A v = v → A ∈ G)
    {B : O3} (hB : B ∈ G) (h1 : B v ≠ v) (h2 : B v ≠ -v) : G = ⊤ := by
  set k : ℝ := 2 * (inner ℝ (B v) v : ℝ) ^ 2 - 1 with hk
  have hBv : ‖B v‖ = 1 := by rw [B.norm_map, hv]
  have hk1 : k < 1 := by
    have a1 : (inner ℝ (B v) v : ℝ) < 1 := by
      refine lt_of_le_of_ne ?_ (fun h => h1 ?_)
      · have := real_inner_le_norm (B v) v
        rwa [hBv, hv, one_mul] at this
      · exact (inner_eq_one_iff_of_norm_eq_one hBv hv).mp h
    have a2 : -1 < (inner ℝ (B v) v : ℝ) := by
      have a3 : (inner ℝ (B v) (-v) : ℝ) < 1 := by
        refine lt_of_le_of_ne ?_ (fun h => h2 ?_)
        · have := real_inner_le_norm (B v) (-v)
          rwa [hBv, norm_neg, hv, one_mul] at this
        · exact (inner_eq_one_iff_of_norm_eq_one hBv (by rw [norm_neg, hv])).mp h
      rw [inner_neg_right] at a3; linarith
    rw [hk]; nlinarith
  have step : ∀ u u' : E3, ‖u'‖ = 1 → k < inner ℝ u' u → (∃ D ∈ G, D v = u) →
      ∃ D ∈ G, D v = u' := by
    rintro _ u' hu' hlt ⟨D, hD, rfl⟩
    have h3 : (inner ℝ (D⁻¹ u') v : ℝ) = inner ℝ u' (D v) := by
      rw [← D.inner_map_map, app_inv]
    obtain ⟨D', hD', h4⟩ := trans_step G hv hs hB (u := D⁻¹ u')
      (by rw [(D⁻¹).norm_map, hu']) (by rw [h3]; exact hlt)
    exact ⟨D * D', G.mul_mem hD hD', by rw [mul_app, h4, app_inv]⟩
  have hall : ∀ u : E3, ‖u‖ = 1 → ∃ D ∈ G, D v = u := by
    have hconn : IsConnected (Metric.sphere (0 : E3) 1) :=
      isConnected_sphere (by rw [← Module.finrank_eq_rank]; simp) 0 zero_le_one
    have : PreconnectedSpace (Metric.sphere (0 : E3) 1) :=
      Subtype.preconnectedSpace hconn.isPreconnected
    let O : Set (Metric.sphere (0 : E3) 1) := {u | ∃ D ∈ G, D v = u}
    have hn : ∀ u : Metric.sphere (0 : E3) 1, ‖(u : E3)‖ = 1 := fun u => by simp
    have hnh : ∀ u : Metric.sphere (0 : E3) 1,
        {u' : Metric.sphere (0 : E3) 1 | k < inner ℝ (u' : E3) (u : E3)} ∈ nhds u := by
      intro u
      apply IsOpen.mem_nhds
      · exact isOpen_lt continuous_const (by fun_prop)
      · simp only [Set.mem_ofPred_eq]; rw [inn_self (hn u)]; exact hk1
    have hO : IsClopen O := by
      constructor
      · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro u hu
        filter_upwards [hnh u] with u' hu' h3
        exact hu (step u' u (hn u) (by rw [real_inner_comm]; exact hu') h3)
      · rw [isOpen_iff_mem_nhds]
        intro u hu
        filter_upwards [hnh u] with u' hu'
        exact step u u' (hn u') hu' hu
    have hU := hO.eq_univ ⟨⟨v, by simp [hv]⟩, 1, G.one_mem, rfl⟩
    intro u hu
    have : (⟨u, by simp [hu]⟩ : Metric.sphere (0 : E3) 1) ∈ O := by rw [hU]; trivial
    exact this
  rw [Subgroup.eq_top_iff']
  intro A
  obtain ⟨C, hC, h3⟩ := hall (A v) (by rw [A.norm_map, hv])
  have h4 : C⁻¹ * A ∈ G := hs _ (by rw [mul_app, ← h3, inv_app])
  have := G.mul_mem hC h4
  rwa [mul_inv_cancel_left] at this

lemma classify (G : Subgroup O3) {v : E3} (hv : ‖v‖ = 1) (hs : ∀ A : O3, A v = v → A ∈ G) :
    G = ⊤ ∨ (∀ A : O3, A ∈ G ↔ A v = v) ∨ (∀ A : O3, A ∈ G ↔ (A v = v ∨ A v = -v)) := by
  by_cases h : ∃ B ∈ G, B v ≠ v ∧ B v ≠ -v
  · obtain ⟨B, hB, h1, h2⟩ := h
    exact Or.inl (transitive G hv hs hB h1 h2)
  push Not at h
  right
  by_cases h' : ∃ B ∈ G, B v = -v
  · right
    obtain ⟨B, hB, h1⟩ := h'
    intro A
    refine ⟨fun hA => ?_, ?_⟩
    · by_cases h2 : A v = v
      · exact Or.inl h2
      · exact Or.inr (h A hA h2)
    · rintro (h2 | h2)
      · exact hs A h2
      · have h3 : B⁻¹ * A ∈ G := hs _ (by rw [mul_app, h2, ← h1, inv_app])
        have := G.mul_mem hB h3
        rwa [mul_inv_cancel_left] at this
  · left
    push Not at h'
    exact fun A => ⟨fun hA => by by_contra h2; exact h' A hA (h A hA h2), hs A⟩

/-- adding a large sphere: every isometry that preserves the new set is linear -/
lemma lift (G : Subgroup O3) {K : Set E3} (hc : IsCompact K) (hK : ∀ A : O3, A '' K = K ↔ A ∈ G) :
    ∃ K : Set E3, IsCompact K ∧ ∀ f : E3 ≃ᵢ E3, f '' K = K ↔ ∃ A ∈ G, ∀ x, f x = A x := by
  obtain ⟨R, hR, hKR⟩ : ∃ R : ℝ, 0 < R ∧ ∀ x ∈ K, ‖x‖ < R := by
    obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
    exact ⟨max R 0 + 1, by positivity, fun x hx => by
      linarith [hR x hx, le_max_left R 0]⟩
  refine ⟨K ∪ Metric.sphere 0 R, hc.union (isCompact_sphere _ _), fun f => ⟨fun hf => ?_, ?_⟩⟩
  · have hle : ∀ x ∈ K ∪ Metric.sphere (0 : E3) R, ‖x‖ ≤ R := by
      rintro x (hx | hx)
      · exact (hKR x hx).le
      · simp at hx; exact hx.le
    have h0 : f 0 = 0 := by
      obtain ⟨p, hp, -⟩ := exists_perp 0
      have hq : ‖R • p‖ = R := by rw [norm_smul, hp, mul_one, Real.norm_of_nonneg hR.le]
      have h1 : ‖f (R • p)‖ ≤ R := hle _ (by
        rw [← hf]; exact Set.mem_image_of_mem _ (Or.inr (by simpa using hq)))
      have h2 : ‖f (-(R • p))‖ ≤ R := hle _ (by
        rw [← hf]; exact Set.mem_image_of_mem _ (Or.inr (by simpa using hq)))
      have h3 : ‖f (R • p) - f (-(R • p))‖ = 2 * R := by
        rw [← dist_eq_norm, f.dist_eq, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, hq]
        norm_num
      have h4 : ‖f 0 - f (R • p)‖ = R := by
        rw [← dist_eq_norm, f.dist_eq, dist_eq_norm, zero_sub, norm_neg, hq]
      have h5 : ‖f 0 - f (-(R • p))‖ = R := by
        rw [← dist_eq_norm, f.dist_eq, dist_eq_norm, zero_sub, neg_neg, hq]
      generalize f (R • p) = a at *
      generalize f (-(R • p)) = b at *
      generalize f 0 = z at *
      have p1 := parallelogram_law_with_norm ℝ a b
      have ha0 := norm_nonneg a
      have hb0 := norm_nonneg b
      have h6 : ‖a + b‖ * ‖a + b‖ ≤ 0 := by rw [h3] at p1; nlinarith
      have h7 : a + b = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (a + b)])
      have h8 : b = -a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h7
      subst h8
      have h9 : ‖a‖ = R := by
        rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul] at h3
        norm_num at h3; exact h3
      have p2 := parallelogram_law_with_norm ℝ z a
      rw [sub_neg_eq_add] at h5
      rw [h4, h5, h9] at p2
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg z])
    let A : O3 := f.toRealLinearIsometryEquivOfMapZero h0
    have hA : ∀ x, A x = f x := fun _ => rfl
    refine ⟨A, (hK A).mp ?_, fun x => (hA x).symm⟩
    have hback : ∀ x ∈ K ∪ Metric.sphere (0 : E3) R, ‖x‖ < R → x ∈ K := by
      rintro x (hx | hx) h
      · exact hx
      · simp at hx; linarith
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      refine hback _ ?_ (by rw [A.norm_map]; exact hKR x hx)
      rw [hA, ← hf]; exact Set.mem_image_of_mem _ (Or.inl hx)
    · intro x hx
      have h1 : x ∈ f '' (K ∪ Metric.sphere (0 : E3) R) := by rw [hf]; exact Or.inl hx
      obtain ⟨y, hy, rfl⟩ := h1
      refine ⟨y, hback y hy ?_, rfl⟩
      have := hKR _ hx
      rwa [← hA, A.norm_map] at this
  · rintro ⟨A, hA, h⟩
    have h1 : (f : E3 → E3) = A := funext h
    rw [h1, Set.image_union, (hK A).mpr hA, A.image_sphere, map_zero]

lemma free_point (G : Subgroup O3) (hfin : (G : Set O3).Finite) :
    ∃ x : E3, x ≠ 0 ∧ ∀ g ∈ G, g ≠ 1 → g x ≠ x := by
  let F : O3 → Submodule ℝ E3 := fun g =>
    LinearMap.eqLocus (g.toLinearEquiv : E3 →ₗ[ℝ] E3) LinearMap.id
  have hF : ∀ g x, x ∈ F g ↔ g x = x := fun g x => Iff.rfl
  have hfs : (insert ⊥ (F '' ((G : Set O3) \ {1}))).Finite :=
    ((hfin.subset Set.sdiff_subset).image F).insert ⊥
  have htop : ⊤ ∉ hfs.toFinset := by
    rw [Set.Finite.mem_toFinset]
    rintro (h | ⟨g, ⟨-, hg⟩, h⟩)
    · exact top_ne_bot h
    · apply hg
      rw [Set.mem_singleton_iff]
      ext1 x
      exact (hF g x).mp (by rw [h]; trivial)
  have := Subspace.biUnion_ne_univ_of_top_notMem htop
  rw [Set.ne_univ_iff_exists_notMem] at this
  obtain ⟨x, hx⟩ := this
  simp only [Set.mem_iUnion, not_exists, Set.Finite.mem_toFinset] at hx
  refine ⟨x, fun h => hx ⊥ (Set.mem_insert _ _) (by simp [h]), fun g hg h1 h => ?_⟩
  exact hx (F g) (Or.inr ⟨g, ⟨hg, h1⟩, rfl⟩) ((hF g x).mpr h)

open Filter Topology in
lemma finite_case (G : Subgroup O3) (hfin : (G : Set O3).Finite) :
    ∃ K : Set E3, IsCompact K ∧ ∀ A : O3, A '' K = K ↔ A ∈ G := by
  obtain ⟨x, hx0, hx⟩ := free_point G hfin
  have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  obtain ⟨δ, hδ, hδx⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ G, g ≠ 1 → δ < ‖g x - x‖ := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ g ∈ (G : Set O3), g ≠ 1 → δ < ‖g x - x‖ := by
      rw [Filter.eventually_all_finite hfin]
      intro g hg
      by_cases h : g = 1
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have : 0 < ‖g x - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hx g hg h))
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds this)] with δ h2 _ using h2
    obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, h2⟩
  let d : Fin 4 → E3 := ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 1 1,
    EuclideanSpace.single 2 1]
  have hd : ∀ i, ‖d i‖ ≤ 1 := by intro i; fin_cases i <;> simp [d]
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ / 16 ∧ ε < ‖x‖ :=
    ⟨min (δ / 16) (‖x‖ / 2), by positivity, min_le_left _ _,
      (min_le_right _ _).trans_lt (by linarith)⟩
  let z : Fin 4 → E3 := fun i => x + ε • d i
  have hεd : ∀ i, ‖ε • d i‖ ≤ ε := by
    intro i; rw [norm_smul, Real.norm_of_nonneg hε.le]; nlinarith [hd i]
  have hz : ∀ i, |‖z i‖ - ‖x‖| ≤ ε := by
    intro i
    refine (abs_norm_sub_norm_le _ _).trans ?_
    simpa [z] using hεd i
  have hzp : ∀ i, 0 < ‖z i‖ := by intro i; linarith [(abs_le.mp (hz i)).1]
  let n : Fin 4 → ℝ := fun i => ‖x‖ + (i : ℕ) * (δ / 16)
  have hnp : ∀ i, 0 < n i := fun i => by positivity
  let c : Fin 4 → ℝ := fun i => n i / ‖z i‖
  have hcp : ∀ i, 0 < c i := fun i => div_pos (hnp i) (hzp i)
  let y : Fin 4 → E3 := fun i => c i • z i
  have hyn : ∀ i, ‖y i‖ = n i := by
    intro i
    simp only [y, norm_smul, Real.norm_of_nonneg (hcp i).le, c]
    exact div_mul_cancel₀ _ (hzp i).ne'
  have hinj : ∀ i j, n i = n j → i = j := by
    intro i j h
    have h1 : ((i : ℕ) : ℝ) * (δ / 16) = (j : ℕ) * (δ / 16) := by simpa [n] using h
    have h2 := mul_right_cancel₀ (by positivity) h1
    exact Fin.ext (by exact_mod_cast h2)
  have hyx : ∀ i, ‖y i - x‖ < δ / 2 := by
    intro i
    have h1 : ‖y i - z i‖ = |n i - ‖z i‖| := by
      have : y i - z i = (c i - 1) • z i := by simp only [y]; module
      rw [this, norm_smul, Real.norm_eq_abs, ← abs_of_pos (hzp i), ← abs_mul, abs_of_pos (hzp i)]
      congr 1
      have := (hzp i).ne'
      simp only [c]; field_simp
    have h2 : ‖z i - x‖ ≤ ε := by simpa [z] using hεd i
    have h3 : |n i - ‖z i‖| ≤ 3 * (δ / 16) + ε := by
      have a1 := abs_le.mp (hz i)
      have a2 : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast Nat.lt_succ_iff.mp i.2
      have a3 : (0:ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      have a4 : ((i : ℕ) : ℝ) * (δ / 16) ≤ 3 * (δ / 16) := by gcongr
      have a5 : 0 ≤ ((i : ℕ) : ℝ) * (δ / 16) := by positivity
      rw [abs_le]
      constructor <;> simp only [n] <;> linarith
    have h4 : y i - x = (y i - z i) + (z i - x) := by abel
    rw [h4]
    refine (norm_add_le _ _).trans_lt ?_
    rw [h1]; linarith
  have hy0 : y 0 = x := by
    have h1 : z 0 = x := by simp [z, d]
    have h2 : c 0 = 1 := by simp only [c, h1, n]; simp [hxp.ne']
    simp only [y, h1, h2, one_smul]
  refine ⟨{p | ∃ g ∈ G, ∃ i, g (y i) = p}, ?_, fun A => ⟨fun hA => ?_, fun hA => ?_⟩⟩
  · apply Set.Finite.isCompact
    refine (hfin.image2 (fun (g : O3) i => g (y i)) (Set.finite_univ (α := Fin 4))).subset ?_
    rintro p ⟨g, hg, i, rfl⟩
    exact ⟨g, hg, i, trivial, rfl⟩
  · have horb : ∀ i, ∃ g ∈ G, A (y i) = g (y i) := by
      intro i
      have h1 : A (y i) ∈ {p | ∃ g ∈ G, ∃ i, g (y i) = p} := by
        rw [← hA]; exact Set.mem_image_of_mem _ ⟨1, G.one_mem, i, rfl⟩
      obtain ⟨g, hg, j, h2⟩ := h1
      have h3 : j = i := by
        apply hinj
        rw [← hyn, ← hyn, ← g.norm_map, h2, A.norm_map]
      rw [h3] at h2
      exact ⟨g, hg, h2.symm⟩
    obtain ⟨g, hg, h0⟩ := horb 0
    rw [hy0] at h0
    have hfix : ∀ i, A (y i) = g (y i) := by
      intro i
      obtain ⟨g', hg', h1⟩ := horb i
      have h2 : g⁻¹ * g' = 1 := by
        by_contra hne
        have h3 := hδx _ (G.mul_mem (G.inv_mem hg) hg') hne
        have h4 : ‖(g⁻¹ * g') x - x‖ = ‖g' x - g x‖ := by
          rw [← g.norm_map, map_sub, mul_app, app_inv]
        have h5 : g' x - g x = g' (x - y i) + A (y i - x) := by
          rw [map_sub, map_sub, h1, h0]; abel
        have h6 := norm_add_le (g' (x - y i)) (A (y i - x))
        rw [g'.norm_map, A.norm_map, norm_sub_rev x] at h6
        rw [h4, h5] at h3
        linarith [hyx i]
      rw [h1, inv_mul_eq_one.mp h2]
    have hzf : ∀ i, A (z i) = g (z i) := by
      intro i
      have h1 := hfix i
      simp only [y, map_smul] at h1
      exact smul_right_injective _ (hcp i).ne' h1
    have hdf : ∀ i, A (d i) = g (d i) := by
      intro i
      have h1 := hzf i
      simp only [z, map_add, map_smul, h0] at h1
      exact smul_right_injective _ hε.ne' (add_left_cancel h1)
    have : A = g := by
      ext1 p
      have hp : p = p 0 • d 1 + p 1 • d 2 + p 2 • d 3 := by apply ext3 <;> simp [d]
      rw [hp]
      simp only [map_add, map_smul, hdf]
    rw [this]; exact hg
  · apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨g, hg, i, rfl⟩, rfl⟩
      exact ⟨A * g, G.mul_mem hA hg, i, rfl⟩
    · rintro _ ⟨g, hg, i, rfl⟩
      exact ⟨(A⁻¹ * g) (y i), ⟨_, G.mul_mem (G.inv_mem hA) hg, i, rfl⟩, by rw [mul_app, app_inv]⟩

lemma easy_cases (G : Subgroup O3) (h : (G : Set O3).Finite ∨ G = ⊤ ∨
        ∃ v : E3, ‖v‖ = 1 ∧
          ((∀ A : O3, A ∈ G ↔ A v = v) ∨ (∀ A : O3, A ∈ G ↔ (A v = v ∨ A v = -v)))) :
    ∃ K : Set E3, IsCompact K ∧ ∀ A : O3, A '' K = K ↔ A ∈ G := by
  rcases h with h | h | ⟨v, -, h | h⟩
  · exact finite_case G h
  · exact ⟨{0}, isCompact_singleton, fun A => by simp [h]⟩
  · exact ⟨{v}, isCompact_singleton, fun A => by rw [h, Set.image_singleton, Set.singleton_eq_singleton_iff]⟩
  · refine ⟨{v, -v}, (Set.toFinite _).isCompact, fun A => ?_⟩
    rw [h, Set.image_pair, map_neg]
    constructor
    · intro h1
      have : A v ∈ ({v, -v} : Set E3) := by rw [← h1]; exact Set.mem_insert _ _
      simpa using this
    · rintro (h1 | h1)
      · rw [h1]
      · rw [h1, neg_neg, Set.pair_comm]

end OMA.P_mo_412537_c2

open OMA.S_mo_412537_c2 OMA.P_mo_412537_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_412537_c2.main := by
  intro G
  tfae_have 2 → 1 := by
    rintro ⟨K, hc, hK⟩
    exact lift G hc hK
  tfae_have 1 → 2 := by
    rintro ⟨K, hc, hK⟩
    refine ⟨K, hc, fun A => (hK A.toIsometryEquiv).trans ⟨?_, fun hA => ⟨A, hA, fun _ => rfl⟩⟩⟩
    rintro ⟨B, hB, h⟩
    have : A = B := by ext1 x; exact h x
    rwa [this]
  tfae_have 3 → 2 := easy_cases G
  tfae_have 2 → 3 := by
    rintro ⟨K, hc, hK⟩
    by_cases hfin : (G : Set O3).Finite
    · exact Or.inl hfin
    · obtain ⟨v, hv, hs⟩ := stab_le G hfin hc.isClosed hK
      rcases classify G hv hs with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨v, hv, h⟩)
  tfae_finish
