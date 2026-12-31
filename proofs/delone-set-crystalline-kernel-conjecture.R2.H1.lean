import OMAReductions.R_delone_set_crystalline_kernel_conjecture_R2
import Mathlib

-- Step delone-set-crystalline-kernel-conjecture.R2.H1: hypothesis H1 of reduction delone-set-crystalline-kernel-conjecture.R2
-- Credit: @djinyus
-- Dolbilin's theorem, with the constant k = 21. If a site x has a local rotation of order at least seven, take a point y
-- of its cluster off the axis. By Dirichlet's approximation theorem some power of the rotation, by a nonzero angle of at
-- most 2 pi / 7, moves y by at most 9/10 of the distance from x to y, and so does its inverse. If y is again such a site,
-- one of these two neighbours is off the axis at y. The distances shrink geometrically, against the packing radius.

namespace DeloneOrders

open OMA.S_delone_set_crystalline_kernel_conjecture
open Metric Set Filter Topology
open scoped RealInnerProductSpace

/-- Rotations of `ℝ³` in coordinates: `A` turns by `θ` about the first vector of the basis `b`. -/
def IsRot (b : OrthonormalBasis (Fin 3) ℝ E3) (θ : ℝ) (A : E3 ≃ₗᵢ[ℝ] E3) : Prop :=
  ∀ x, ⟪b 0, A x⟫ = ⟪b 0, x⟫ ∧ ⟪b 1, A x⟫ = Real.cos θ * ⟪b 1, x⟫ - Real.sin θ * ⟪b 2, x⟫ ∧
    ⟪b 2, A x⟫ = Real.sin θ * ⟪b 1, x⟫ + Real.cos θ * ⟪b 2, x⟫

/-- A rotation of `ℝ³` fixes a nonzero vector. -/
lemma exists_fixed (A : E3 ≃ₗᵢ[ℝ] E3) (hA : LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) :
    ∃ p : E3, p ≠ 0 ∧ A p = p := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let M : Matrix (Fin 3) (Fin 3) ℝ := LinearMap.toMatrix e.toBasis e.toBasis (A.toLinearEquiv : E3 →ₗ[ℝ] E3)
  have hM : M.det = 1 := by simp only [M]; rw [LinearMap.det_toMatrix, hA]
  have hMt : M.transpose * M = 1 := by
    ext i j
    have h1 : ∀ k l, M k l = ⟪e k, A (e l)⟫ := fun k l => by
      simp only [M, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
      rfl
    simp only [Matrix.mul_apply, Matrix.transpose_apply, h1]
    have h2 : ∑ k, ⟪e k, A (e i)⟫ * ⟪e k, A (e j)⟫ = ⟪A (e i), A (e j)⟫ := by
      rw [← e.sum_inner_mul_inner]
      exact Finset.sum_congr rfl fun k _ => by rw [real_inner_comm]
    rw [h2, A.inner_map_map, e.inner_eq_ite, Matrix.one_apply]
  have h0 : (M - 1).det = 0 := by
    have h1 : (M - 1).det = (M.transpose - 1).det := by
      rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one]
    have h2 : M.transpose - 1 = M.transpose * (1 - M) := by rw [mul_sub, mul_one, hMt]
    have h3 : (1 - M).det = -(M - 1).det := by
      rw [← neg_sub, Matrix.det_neg]; simp; norm_num
    rw [h2, Matrix.det_mul, Matrix.det_transpose, hM, one_mul, h3] at h1
    linarith
  have h1 : LinearMap.det ((A.toLinearEquiv : E3 →ₗ[ℝ] E3) - LinearMap.id) = 0 := by
    rw [← LinearMap.det_toMatrix e.toBasis, map_sub, LinearMap.toMatrix_id]
    exact h0
  obtain ⟨p, hp, hp0⟩ := (Submodule.ne_bot_iff _).mp (LinearMap.bot_lt_ker_of_det_eq_zero h1).ne'
  refine ⟨p, hp0, ?_⟩
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hp
  exact hp

/-- Every linear isometry of `ℝ³` of determinant one is a rotation about an axis. -/
lemma exists_isRot (A : E3 ≃ₗᵢ[ℝ] E3) (hA : LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) : ∃ b θ, IsRot b θ A := by
  obtain ⟨p, hp0, hp⟩ := exists_fixed A hA
  have hn : 0 < ‖p‖ := norm_pos_iff.mpr hp0
  have ho : Orthonormal ℝ (({0} : Set (Fin 3)).restrict fun _ => ‖p‖⁻¹ • p) := by
    constructor
    · intro i
      change ‖‖p‖⁻¹ • p‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      exact absurd (Subtype.ext ((mem_singleton_iff.mp hi).trans (mem_singleton_iff.mp hj).symm)) hij
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = ‖p‖⁻¹ • p := hb 0 rfl
  have f0 : A (b 0) = b 0 := by rw [hb0, map_smul, hp]
  have bi : ∀ i j, ⟪b i, b j⟫ = if i = j then (1 : ℝ) else 0 := fun i j => b.inner_eq_ite i j
  have r0 : ∀ x, ⟪b 0, A x⟫ = ⟪b 0, x⟫ := fun x => by
    conv_lhs => rw [← f0]
    exact A.inner_map_map _ _
  have ex : ∀ x : E3, x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • b 1 + ⟪b 2, x⟫ • b 2 := fun x => by
    have := b.sum_repr' x
    rw [Fin.sum_univ_three] at this
    exact this.symm
  have par : ∀ x y : E3, ⟪x, y⟫ = ⟪b 0, x⟫ * ⟪b 0, y⟫ + ⟪b 1, x⟫ * ⟪b 1, y⟫ + ⟪b 2, x⟫ * ⟪b 2, y⟫ := fun x y => by
    have := b.sum_inner_mul_inner x y
    rw [Fin.sum_univ_three] at this
    rw [← this, real_inner_comm x, real_inner_comm x, real_inner_comm x]
  set a := ⟪b 1, A (b 1)⟫ with ha
  set c := ⟪b 1, A (b 2)⟫ with hc
  set s := ⟪b 2, A (b 1)⟫ with hs
  set d := ⟪b 2, A (b 2)⟫ with hd
  have z1 : ⟪b 0, A (b 1)⟫ = 0 := by rw [r0, bi]; simp
  have z2 : ⟪b 0, A (b 2)⟫ = 0 := by rw [r0, bi]; simp
  have n1 : a ^ 2 + s ^ 2 = 1 := by
    have h := par (A (b 1)) (A (b 1))
    rw [A.inner_map_map, bi, z1, ← ha, ← hs] at h
    simp at h; nlinarith
  have n2 : c ^ 2 + d ^ 2 = 1 := by
    have h := par (A (b 2)) (A (b 2))
    rw [A.inner_map_map, bi, z2, ← hc, ← hd] at h
    simp at h; nlinarith
  have hdet : a * d - c * s = 1 := by
    have h1 : (LinearMap.toMatrix b.toBasis b.toBasis (A.toLinearEquiv : E3 →ₗ[ℝ] E3)).det = 1 := by
      rw [LinearMap.det_toMatrix, hA]
    have h2 : ∀ k l, LinearMap.toMatrix b.toBasis b.toBasis (A.toLinearEquiv : E3 →ₗ[ℝ] E3) k l = ⟪b k, A (b l)⟫ := fun k l => by
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
      rfl
    rw [Matrix.det_fin_three] at h1
    simp only [h2, f0, bi, z1, z2, ← ha, ← hc, ← hs, ← hd] at h1
    simp at h1
    linarith
  have hsum : (d - a) ^ 2 + (c + s) ^ 2 = 0 := by nlinarith
  have e1 : d = a := by nlinarith [sq_nonneg (d - a), sq_nonneg (c + s)]
  have e2 : c = -s := by nlinarith [sq_nonneg (d - a), sq_nonneg (c + s)]
  let z : ℂ := ⟨a, s⟩
  have hz : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp only [z]; nlinarith
    nlinarith [norm_nonneg z]
  have ca : Real.cos z.arg = a := by
    have := Complex.norm_mul_cos_arg z
    rw [hz, one_mul] at this; exact this
  have sa : Real.sin z.arg = s := by
    have := Complex.norm_mul_sin_arg z
    rw [hz, one_mul] at this; exact this
  have o1 : ⟪b 1, b 0⟫ = 0 := by rw [bi]; exact if_neg (by decide)
  have o2 : ⟪b 2, b 0⟫ = 0 := by rw [bi]; exact if_neg (by decide)
  have eA : ∀ x, A x = ⟪b 0, x⟫ • b 0 + ⟪b 1, x⟫ • A (b 1) + ⟪b 2, x⟫ • A (b 2) := fun x => by
    have h := congrArg A (ex x)
    rw [map_add, map_add, map_smul, map_smul, map_smul, f0] at h
    exact h
  refine ⟨b, z.arg, fun x => ⟨r0 x, ?_, ?_⟩⟩
  · rw [eA x, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, o1, ← ha, ← hc, ca, sa, e2]
    ring
  · rw [eA x, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, o2, ← hs, ← hd, ca, sa, e1]
    ring

lemma ext_inner {b : OrthonormalBasis (Fin 3) ℝ E3} {x y : E3} (h0 : ⟪b 0, x⟫ = ⟪b 0, y⟫) (h1 : ⟪b 1, x⟫ = ⟪b 1, y⟫)
    (h2 : ⟪b 2, x⟫ = ⟪b 2, y⟫) : x = y := by
  rw [← b.sum_repr' x, ← b.sum_repr' y, Fin.sum_univ_three, Fin.sum_univ_three]
  exact congrArg₂ _ (congrArg₂ _ (congrArg (· • b 0) h0) (congrArg (· • b 1) h1)) (congrArg (· • b 2) h2)

lemma IsRot.mul {b : OrthonormalBasis (Fin 3) ℝ E3} {θ η : ℝ} {A B : E3 ≃ₗᵢ[ℝ] E3} (hA : IsRot b θ A) (hB : IsRot b η B) :
    IsRot b (θ + η) (A * B) := by
  intro x
  obtain ⟨a0, a1, a2⟩ := hA (B x)
  obtain ⟨b0, b1, b2⟩ := hB x
  have e : (A * B) x = A (B x) := rfl
  rw [e, a0, a1, a2, b0, b1, b2, Real.cos_add, Real.sin_add]
  exact ⟨rfl, by ring, by ring⟩

lemma IsRot.pow {b : OrthonormalBasis (Fin 3) ℝ E3} {θ : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} (hA : IsRot b θ A) (m : ℕ) :
    IsRot b (m * θ) (A ^ m) := by
  induction m with
  | zero => intro x; simp
  | succ m ih =>
    have h := ih.mul hA
    rw [pow_succ]
    have e : ((m + 1 : ℕ) : ℝ) * θ = m * θ + θ := by push_cast; ring
    rw [e]; exact h

lemma IsRot.congr {b : OrthonormalBasis (Fin 3) ℝ E3} {θ η : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} (hA : IsRot b θ A)
    (hc : Real.cos η = Real.cos θ) (hs : Real.sin η = Real.sin θ) : IsRot b η A := by
  intro x; rw [hc, hs]; exact hA x

lemma IsRot.eq_one {b : OrthonormalBasis (Fin 3) ℝ E3} {θ : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} (hA : IsRot b θ A) (hc : Real.cos θ = 1) :
    A = 1 := by
  have hs : Real.sin θ = 0 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  ext1 x
  obtain ⟨a0, a1, a2⟩ := hA x
  rw [hc, hs] at a1 a2
  exact ext_inner (b := b) a0 (by simpa using a1) (by simpa using a2)

lemma IsRot.symm {b : OrthonormalBasis (Fin 3) ℝ E3} {θ : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} (hA : IsRot b θ A) : IsRot b (-θ) A.symm := by
  intro x
  obtain ⟨a0, a1, a2⟩ := hA (A.symm x)
  rw [A.apply_symm_apply] at a0 a1 a2
  have h := Real.sin_sq_add_cos_sq θ
  rw [Real.cos_neg, Real.sin_neg, a0, a1, a2]
  refine ⟨rfl, ?_, ?_⟩
  · linear_combination (-⟪b 1, A.symm x⟫) * h
  · linear_combination (-⟪b 2, A.symm x⟫) * h

/-- A vector fixed by a nontrivial rotation lies on the axis. -/
lemma IsRot.fixed {b : OrthonormalBasis (Fin 3) ℝ E3} {θ : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} (hA : IsRot b θ A) (hc : Real.cos θ ≠ 1)
    {x : E3} (hx : A x = x) : ⟪b 1, x⟫ = 0 ∧ ⟪b 2, x⟫ = 0 := by
  obtain ⟨-, a1, a2⟩ := hA x
  rw [hx] at a1 a2
  have h := Real.sin_sq_add_cos_sq θ
  have hc' : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one θ) hc
  set u := ⟪b 1, x⟫
  set v := ⟪b 2, x⟫
  have k : (2 - 2 * Real.cos θ) * (u ^ 2 + v ^ 2) = 0 := by
    linear_combination 2 * u * a1 + 2 * v * a2
  have k2 : u ^ 2 + v ^ 2 = 0 := by
    rcases mul_eq_zero.mp k with h1 | h1
    · linarith
    · exact h1
  constructor <;> nlinarith [sq_nonneg u, sq_nonneg v]

lemma fixed_iff_axis {b : OrthonormalBasis (Fin 3) ℝ E3} {θ : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} (hA : IsRot b θ A)
    {x : E3} (hx : A x ≠ x) : 0 < ⟪b 1, x⟫ ^ 2 + ⟪b 2, x⟫ ^ 2 := by
  by_contra h
  have h1 : ⟪b 1, x⟫ = 0 := by nlinarith [sq_nonneg ⟪b 1, x⟫, sq_nonneg ⟪b 2, x⟫]
  have h2 : ⟪b 2, x⟫ = 0 := by nlinarith [sq_nonneg ⟪b 1, x⟫, sq_nonneg ⟪b 2, x⟫]
  obtain ⟨a0, a1, a2⟩ := hA x
  exact hx (ext_inner (b := b) a0 (by rw [a1, h1, h2]; ring) (by rw [a2, h1, h2]; ring))

lemma norm_sq_coord (b : OrthonormalBasis (Fin 3) ℝ E3) (x : E3) : ‖x‖ ^ 2 = ⟪b 0, x⟫ ^ 2 + ⟪b 1, x⟫ ^ 2 + ⟪b 2, x⟫ ^ 2 := by
  have h := b.sum_sq_norm_inner_right x
  rw [Fin.sum_univ_three] at h
  rw [← h]; simp

/-- A small rotation moves points little. -/
lemma IsRot.dist {b : OrthonormalBasis (Fin 3) ℝ E3} {θ : ℝ} {A : E3 ≃ₗᵢ[ℝ] E3} (hA : IsRot b θ A) (hθ : |θ| ≤ 9 / 10) (x : E3) :
    ‖A x - x‖ ≤ 9 / 10 * ‖x‖ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  obtain ⟨a0, a1, a2⟩ := hA x
  rw [mul_pow, norm_sq_coord b, norm_sq_coord b]
  simp only [inner_sub_right, a0, a1, a2]
  have h := Real.sin_sq_add_cos_sq θ
  have h1 := Real.one_sub_sq_div_two_le_cos (x := θ)
  have h2 : θ ^ 2 ≤ (9 / 10) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hθ 2
  set u := ⟪b 1, x⟫
  set v := ⟪b 2, x⟫
  have e : (Real.cos θ * u - Real.sin θ * v - u) ^ 2 + (Real.sin θ * u + Real.cos θ * v - v) ^ 2 = (2 - 2 * Real.cos θ) * (u ^ 2 + v ^ 2) := by
    linear_combination (u ^ 2 + v ^ 2) * h
  have e2 : (2 - 2 * Real.cos θ) * (u ^ 2 + v ^ 2) ≤ (9 / 10) ^ 2 * (u ^ 2 + v ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  nlinarith [sq_nonneg ⟪b 0, x⟫]

/-- A rotation of infinite order, or of order at least seven, has a nontrivial power with a small angle. -/
lemma small_power {A : E3 ≃ₗᵢ[ℝ] E3} (hA : LinearMap.det (A.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1)
    (ho : orderOf A ∉ ({1, 2, 3, 4, 5, 6} : Set ℕ)) :
    ∃ b θ t, ∃ m : ℕ, IsRot b θ A ∧ IsRot b t (A ^ m) ∧ |t| ≤ 9 / 10 ∧ Real.cos t ≠ 1 := by
  obtain ⟨b, θ, h⟩ := exists_isRot A hA
  obtain ⟨j, k, k0, k6, hk⟩ := Real.exists_int_int_abs_mul_sub_le (θ / (2 * Real.pi)) (show 0 < 6 by norm_num)
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le k0.le
  have m0 : 0 < m := by exact_mod_cast k0
  have m6 : m ≤ 6 := by exact_mod_cast k6
  have pi0 := Real.pi_pos
  set t := m * θ - j * (2 * Real.pi) with ht
  have ct : Real.cos t = Real.cos (m * θ) := Real.cos_sub_int_mul_two_pi _ _
  have st : Real.sin t = Real.sin (m * θ) := Real.sin_sub_int_mul_two_pi _ _
  have hr := (h.pow m).congr ct st
  refine ⟨b, θ, t, m, h, hr, ?_, fun hc => ho ?_⟩
  · have e : t = 2 * Real.pi * (((m : ℤ) : ℝ) * (θ / (2 * Real.pi)) - j) := by
      rw [ht]; push_cast; field_simp
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have h1 : 2 * Real.pi * |((m : ℤ) : ℝ) * (θ / (2 * Real.pi)) - j| ≤ 2 * Real.pi * (1 / ((6 : ℕ) + 1)) :=
      mul_le_mul_of_nonneg_left hk (by positivity)
    refine h1.trans ?_
    have := Real.pi_lt_d2
    push_cast; linarith
  · have h1 : A ^ m = 1 := hr.eq_one hc
    have h2 : orderOf A ∣ m := orderOf_dvd_of_pow_eq_one h1
    have h3 : orderOf A ≤ m := Nat.le_of_dvd m0 h2
    have h4 : 0 < orderOf A := Nat.pos_of_dvd_of_pos h2 m0
    simp only [mem_insert_iff, mem_singleton_iff]
    omega

/-- The two neighbours of a point on a small orbit cannot both be on the axis of another rotation through that point. -/
lemma neighbours {b : OrthonormalBasis (Fin 3) ℝ E3} {t : ℝ} {B C : E3 ≃ₗᵢ[ℝ] E3} (hB : IsRot b t B) (ht : |t| ≤ 9 / 10)
    (hc : Real.cos t ≠ 1) (hC : LinearMap.det (C.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) (hC1 : C ≠ 1) {x : E3}
    (hx : 0 < ⟪b 1, x⟫ ^ 2 + ⟪b 2, x⟫ ^ 2) : C (B x - x) ≠ B x - x ∨ C (B.symm x - x) ≠ B.symm x - x := by
  by_contra hcon
  push Not at hcon
  obtain ⟨h1, h2⟩ := hcon
  obtain ⟨c, η, hr⟩ := exists_isRot C hC
  have hη : Real.cos η ≠ 1 := fun h => hC1 (hr.eq_one h)
  set p := B x - x
  set q := B.symm x - x
  have ha : C (p + q) = p + q := by rw [map_add, h1, h2]
  have hb : C (p - q) = p - q := by rw [map_sub, h1, h2]
  obtain ⟨a1, a2⟩ := hr.fixed hη ha
  obtain ⟨b1, b2⟩ := hr.fixed hη hb
  have n1 := norm_sq_coord c (p + q)
  have n2 := norm_sq_coord c (p - q)
  rw [a1, a2] at n1
  rw [b1, b2] at n2
  -- the two vectors are orthogonal
  have io : ⟪p + q, p - q⟫ = 0 := by
    have np : ‖p‖ = ‖q‖ := by
      have : q = -(B.symm p) := by simp only [p, q, map_sub, B.symm_apply_apply]; abel
      rw [this, norm_neg, LinearIsometryEquiv.norm_map]
    rw [inner_add_left, inner_sub_right p p q, inner_sub_right q p q, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, np, real_inner_comm p q]
    ring
  have i2 : ⟪c 0, p + q⟫ * ⟪c 0, p - q⟫ = 0 := by
    have := c.sum_inner_mul_inner (p + q) (p - q)
    rw [Fin.sum_univ_three, b1, b2, io, real_inner_comm] at this
    linarith
  -- both are nonzero
  obtain ⟨u0, u1, u2⟩ := hB x
  obtain ⟨v0, v1, v2⟩ := hB.symm x
  rw [Real.cos_neg, Real.sin_neg] at v1 v2
  have h := Real.sin_sq_add_cos_sq t
  have hs : Real.sin t ≠ 0 := by
    intro hs
    have h3 := Real.one_sub_sq_div_two_le_cos (x := t)
    have h4 : t ^ 2 ≤ (9 / 10) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [hs] at h
    have h5 : (Real.cos t - 1) * (Real.cos t + 1) = 0 := by linarith
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact hc (by linarith)
    · linarith
  have m1 : ‖p + q‖ ^ 2 = 4 * (Real.cos t - 1) ^ 2 * (⟪b 1, x⟫ ^ 2 + ⟪b 2, x⟫ ^ 2) := by
    rw [norm_sq_coord b]
    simp only [p, q, inner_add_right, inner_sub_right, u0, u1, u2, v0, v1, v2]
    ring
  have m2 : ‖p - q‖ ^ 2 = 4 * Real.sin t ^ 2 * (⟪b 1, x⟫ ^ 2 + ⟪b 2, x⟫ ^ 2) := by
    rw [norm_sq_coord b]
    simp only [p, q, inner_sub_right, u0, u1, u2, v0, v1, v2]
    ring
  have hc1 : Real.cos t - 1 ≠ 0 := sub_ne_zero.mpr hc
  have w1 : 0 < ‖p + q‖ ^ 2 := by rw [m1]; positivity
  have w2 : 0 < ‖p - q‖ ^ 2 := by rw [m2]; positivity
  rcases mul_eq_zero.mp i2 with h7 | h7
  · rw [h7] at n1; norm_num at n1; rw [n1] at w1; norm_num at w1
  · rw [h7] at n2; norm_num at n2; rw [n2] at w2; norm_num at w2

/-- A set with a packing radius has finitely many points in a ball. -/
lemma finite_ball {X : Set E3} {r : ℝ} (h : IsPackingRadius X r) (x : E3) (ρ : ℝ) : (X ∩ closedBall x ρ).Finite := by
  obtain ⟨t, -, ht, hc⟩ := (isCompact_closedBall x ρ).finite_cover_balls h.1
  refine (ht.biUnion fun c _ => (h.2 c).finite).subset ?_
  rintro y ⟨hy, hy2⟩
  obtain ⟨c, hc1, hc2⟩ := mem_iUnion₂.mp (hc hy2)
  exact mem_iUnion₂.mpr ⟨c, hc1, hy, hc2⟩

/-- The cluster of radius `2R` has a point strictly on each side of each plane through its centre. -/
lemma side {X : Set E3} {r R : ℝ} (h : IsPackingRadius X r) (hR : IsCoveringRadius X R) (x : E3) {v : E3} (hv : ‖v‖ = 1) :
    ∃ y ∈ X, dist y x ≤ 2 * R ∧ 0 < ⟪v, y - x⟫ := by
  have R0 : 0 ≤ R := by
    obtain ⟨y, -, hy⟩ := hR x
    exact dist_nonneg.trans (mem_closedBall.mp hy)
  have hf : {y ∈ X ∩ closedBall x (2 * R + 1) | 2 * R < dist y x}.Finite := (finite_ball h x _).subset fun y hy => hy.1
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ {y ∈ X ∩ closedBall x (2 * R + 1) | 2 * R < dist y x}, 2 * R + ε < dist y x := by
    refine (eventually_all_finite hf).mpr fun y hy => ?_
    have : 0 < dist y x - 2 * R := by linarith [hy.2]
    filter_upwards [Ioo_mem_nhdsGT this] with ε hε
    linarith [hε.2]
  obtain ⟨ε, h2, h3⟩ := (h1.and (Ioo_mem_nhdsGT one_pos)).exists
  obtain ⟨y, hy, hy2⟩ := hR (x + (R + ε) • v)
  rw [mem_closedBall, dist_eq_norm] at hy2
  have ed : y - x = (y - (x + (R + ε) • v)) + (R + ε) • v := by abel
  have d1 : dist y x ≤ 2 * R + ε := by
    rw [dist_eq_norm, ed]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hv, mul_one, Real.norm_of_nonneg (by linarith [h3.1])]
    linarith
  refine ⟨y, hy, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have := h2 y ⟨⟨hy, mem_closedBall.mpr (by linarith [h3.2])⟩, hc⟩
    linarith
  · rw [ed, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
    have k1 := abs_real_inner_le_norm v (y - (x + (R + ε) • v))
    rw [hv, one_mul] at k1
    have k2 := (abs_le.mp (k1.trans hy2)).1
    have k3 := h3.1
    linarith

/-- Powers of a local rotation, and their inverses, keep the points of the cluster in the set. -/
lemma orbit {X : Set E3} {R : ℝ} {x : E3} {A : E3 ≃ₗᵢ[ℝ] E3} (hA : A ∈ localRotations X R x) (m : ℕ) {y : E3}
    (hy : y ∈ cluster X x (2 * R)) :
    x + (A ^ m) (y - x) ∈ cluster X x (2 * R) ∧ x + (A ^ m).symm (y - x) ∈ cluster X x (2 * R) := by
  have h1 : ∀ z ∈ cluster X x (2 * R), x + A (z - x) ∈ cluster X x (2 * R) := fun z hz => by
    have := mem_image_of_mem (about x A) hz
    rw [hA.2] at this; exact this
  have h2 : ∀ z ∈ cluster X x (2 * R), x + A.symm (z - x) ∈ cluster X x (2 * R) := fun z hz => by
    rw [← hA.2] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    simp only [about, add_sub_cancel_left, A.symm_apply_apply, add_sub_cancel]
    exact hw
  induction m with
  | zero =>
    have e : x + (y - x) = y := by abel
    refine ⟨?_, ?_⟩
    · change x + (y - x) ∈ _; rw [e]; exact hy
    · change x + (y - x) ∈ _; rw [e]; exact hy
  | succ m ih =>
    constructor
    · have := h1 _ ih.1
      rw [add_sub_cancel_left] at this
      rw [pow_succ']; exact this
    · have := h2 _ ih.2
      rw [add_sub_cancel_left] at this
      rw [pow_succ]; exact this

/-- One step of the descent. -/
lemma descend {X : Set E3} {R : ℝ} {x y : E3} {A C : E3 ≃ₗᵢ[ℝ] E3} (hA : A ∈ localRotations X R x)
    (ho : orderOf A ∉ ({1, 2, 3, 4, 5, 6} : Set ℕ)) (hy : y ∈ X) (hd : dist y x ≤ 2 * R) (hm : A (y - x) ≠ y - x)
    (hC : LinearMap.det (C.toLinearEquiv : E3 →ₗ[ℝ] E3) = 1) (hC1 : C ≠ 1) :
    ∃ z ∈ X, dist z y ≤ 9 / 10 * dist y x ∧ C (z - y) ≠ z - y := by
  obtain ⟨b, θ, t, m, h1, h2, h3, h4⟩ := small_power hA.1 ho
  have hx := fixed_iff_axis h1 hm
  obtain ⟨o1, o2⟩ := orbit hA m (y := y) ⟨hy, mem_closedBall.mpr hd⟩
  have e : ∀ v : E3, x + v - y = v - (y - x) := fun v => by abel
  have h5 : IsRot b (-t) (A ^ m).symm := h2.symm
  rcases neighbours h2 h3 h4 hC hC1 hx with h | h
  · refine ⟨_, o1.1, ?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm, e]; exact h2.dist h3 _
    · rw [e]; exact h
  · refine ⟨_, o2.1, ?_, ?_⟩
    · rw [dist_eq_norm, dist_eq_norm, e]; exact h5.dist (by rwa [abs_neg]) _
    · rw [e]; exact h

/-- Dolbilin's theorem: sites whose local rotations all have order at most six are relatively dense. -/
theorem relatively_dense (X : Set E3) (r R : ℝ) (hr : IsPackingRadius X r) (hR : IsCoveringRadius X R) (a : E3) :
    ({x ∈ X | ∀ A ∈ localRotations X R x, orderOf A ∈ ({1, 2, 3, 4, 5, 6} : Set ℕ)} ∩ closedBall a (21 * R)).Nonempty := by
  by_contra hne
  have R0 : 0 ≤ R := by
    obtain ⟨y, -, hy⟩ := hR a
    exact dist_nonneg.trans (mem_closedBall.mp hy)
  have bad : ∀ x ∈ X, dist x a ≤ 21 * R → ∃ A ∈ localRotations X R x, orderOf A ∉ ({1, 2, 3, 4, 5, 6} : Set ℕ) := by
    intro x hx hd
    by_contra hc
    push Not at hc
    exact hne ⟨x, ⟨hx, hc⟩, mem_closedBall.mpr hd⟩
  have ne1 : ∀ {A : E3 ≃ₗᵢ[ℝ] E3}, orderOf A ∉ ({1, 2, 3, 4, 5, 6} : Set ℕ) → A ≠ 1 := by
    rintro A h rfl
    exact h (by simp)
  have key : ∀ n : ℕ, ∃ x ∈ X, ∃ y ∈ X, ∃ A ∈ localRotations X R x, orderOf A ∉ ({1, 2, 3, 4, 5, 6} : Set ℕ) ∧
      dist y x ≤ 2 * R * (9 / 10) ^ n ∧ A (y - x) ≠ y - x ∧ dist y a ≤ R + 20 * R * (1 - (9 / 10) ^ (n + 1)) := by
    intro n
    induction n with
    | zero =>
      obtain ⟨x, hx, hxa⟩ := hR a
      rw [mem_closedBall] at hxa
      obtain ⟨A, hA, ho⟩ := bad x hx (by linarith)
      obtain ⟨b, θ, h⟩ := exists_isRot A hA.1
      have hc : Real.cos θ ≠ 1 := fun hc => ne1 ho (h.eq_one hc)
      obtain ⟨y, hy, hd, hs⟩ := side hr hR x (b.orthonormal.1 1)
      refine ⟨x, hx, y, hy, A, hA, ho, by simpa using hd, fun hf => ?_, ?_⟩
      · exact hs.ne' (h.fixed hc hf).1
      · have := dist_triangle y x a
        norm_num
        linarith
    | succ n ih =>
      obtain ⟨x, -, y, hy, A, hA, ho, hd, hm, hya⟩ := ih
      have p0 : (0 : ℝ) ≤ (9 / 10) ^ (n + 1) := by positivity
      have p1 : ((9 : ℝ) / 10) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      obtain ⟨C, hC, hoC⟩ := bad y hy (by nlinarith)
      obtain ⟨z, hz, hzy, hzm⟩ := descend hA ho hy (hd.trans (by nlinarith)) hm hC.1 (ne1 hoC)
      have hzy' : dist z y ≤ 2 * R * (9 / 10) ^ (n + 1) := by
        rw [pow_succ]; linarith
      refine ⟨y, hy, z, hz, C, hC, hoC, hzy', hzm, ?_⟩
      have := dist_triangle z y a
      have e : ((9 : ℝ) / 10) ^ (n + 1 + 1) = (9 / 10) ^ (n + 1) * (9 / 10) := pow_succ _ _
      rw [e]
      linarith
  have lim : Tendsto (fun n : ℕ => 2 * R * (9 / 10 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 10) (by norm_num)).const_mul (2 * R)
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds hr.1)).exists
  obtain ⟨x, hx, y, hy, A, -, -, hd, hm, -⟩ := key n
  have : y = x := hr.2 x ⟨hy, mem_ball.mpr (hd.trans_lt hn)⟩ ⟨hx, mem_ball_self hr.1⟩
  exact hm (by rw [this, sub_self, map_zero])

theorem target : ∃ k : ℝ, ∀ (X : Set E3) (r R : ℝ), IsPackingRadius X r → IsCoveringRadius X R →
    (∀ R', IsCoveringRadius X R' → R ≤ R') →
    ∀ a : E3,
      ({x ∈ X | ∀ A ∈ localRotations X R x,
          orderOf A ∈ ({1, 2, 3, 4, 5, 6} : Set ℕ)} ∩
        Metric.closedBall a (k * R)).Nonempty :=
  ⟨21, fun X r R h1 h2 _ a => relatively_dense X r R h1 h2 a⟩

end DeloneOrders

/-- Sites whose local rotations all have order at most six are relatively dense. -/
theorem OMA.solution : OMA.R_delone_set_crystalline_kernel_conjecture_R2.H1 := DeloneOrders.target
