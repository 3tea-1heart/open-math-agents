import OMAStatements.S_mo_405202_c2

namespace OMA.P_mo_405202_c2
open OMA.S_mo_405202_c2

section wood
variable {n : ℕ}

lemma unit_scale (F : E n →ₗ[ℝ] E n) (hF : IsUnitField F) (x : E n) :
    ‖F x‖ = ‖x‖ ∧ inner ℝ (F x) x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h1 : ‖(‖x‖⁻¹ • x)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  obtain ⟨h2, h3⟩ := hF _ h1
  rw [map_smul, norm_smul, norm_inv, norm_norm] at h2
  rw [map_smul, inner_smul_left, inner_smul_right] at h3
  constructor
  · field_simp at h2
    exact h2
  · simpa [hn] using h3

lemma skew (F : E n →ₗ[ℝ] E n) (hF : IsUnitField F) (x y : E n) :
    inner ℝ (F x) y = - inner ℝ x (F y) := by
  have h := (unit_scale F hF (x + y)).2
  have h1 := (unit_scale F hF x).2
  have h2 := (unit_scale F hF y).2
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, h1, h2] at h
  rw [real_inner_comm (F y) x]
  linarith

lemma isom (F : E n →ₗ[ℝ] E n) (hF : IsUnitField F) (x y : E n) :
    inner ℝ (F x) (F y) = inner ℝ x y :=
  LinearIsometry.inner_map_map ⟨F, fun x => (unit_scale F hF x).1⟩ x y

/-- The radial part of the Laplacian of a Wood field vanishes. -/
lemma wood_lap (A B : E n →ₗ[ℝ] E n) (hA : IsUnitField A) (hB : IsUnitField B)
    (Q : E n → E n)
    (hQ : ∀ x, Q x = -(‖x‖ ^ 2) • A x + (2 * inner ℝ (A x) (B x)) • B x) (z : E n) :
    ∑ i, inner ℝ (Q (z + EuclideanSpace.basisFun (Fin n) ℝ i) +
      Q (z - EuclideanSpace.basisFun (Fin n) ℝ i) - (2 : ℝ) • Q z) z = 0 := by
  have key : ∀ e : E n, inner ℝ (Q (z + e) + Q (z - e) - (2 : ℝ) • Q z) z =
      4 * (inner ℝ z e * inner ℝ e (A z))
      + 4 * (inner ℝ (B (A z) + A (B z)) e * inner ℝ e (B z)) := by
    intro e
    have a0 := (unit_scale A hA z).2
    have b0 := (unit_scale B hB z).2
    have a1 : inner ℝ (A e) z = - inner ℝ e (A z) := skew A hA e z
    have b1 : inner ℝ (B e) z = - inner ℝ e (B z) := skew B hB e z
    have c1 : inner ℝ (B (A z) + A (B z)) e =
        - inner ℝ (A z) (B e) - inner ℝ (A e) (B z) := by
      rw [inner_add_left, skew B hB (A z) e, skew A hA (B z) e, real_inner_comm (A e) (B z)]
      ring
    have hp : ‖z + e‖ ^ 2 = ‖z‖ ^ 2 + 2 * inner ℝ z e + ‖e‖ ^ 2 := norm_add_sq_real z e
    have hm : ‖z - e‖ ^ 2 = ‖z‖ ^ 2 - 2 * inner ℝ z e + ‖e‖ ^ 2 := norm_sub_sq_real z e
    rw [c1, hQ, hQ, hQ, hp, hm]
    simp only [map_add, map_sub, inner_add_left, inner_sub_left, inner_add_right,
      inner_sub_right, real_inner_smul_left, a0, b0, a1, b1]
    ring
  simp only [key]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    OrthonormalBasis.sum_inner_mul_inner, OrthonormalBasis.sum_inner_mul_inner,
    inner_add_left, isom B hB, (unit_scale A hA z).2, (unit_scale A hA (B z)).2,
    real_inner_comm, (unit_scale A hA z).2]
  ring

end wood

section field
variable {R : Type*} [CommRing R]

def v1 (x : Fin 12 → R) : Fin 12 → R :=
  ![-x 1, x 0, -x 3, x 2, -x 5, x 4, -x 7, x 6, -x 9, x 8, -x 11, x 10]
def v2 (x : Fin 12 → R) : Fin 12 → R :=
  ![-x 2, x 3, x 0, -x 1, -x 6, x 7, x 4, -x 5, -x 10, x 11, x 8, -x 9]
def v3 (x : Fin 12 → R) : Fin 12 → R :=
  ![-x 3, -x 2, x 1, x 0, -x 7, -x 6, x 5, x 4, -x 11, -x 10, x 9, x 8]
def ff (x : Fin 12 → R) : Fin 12 → R :=
  ![-x 1, x 0, x 3, -x 2, -x 5, x 4, x 7, -x 6, -x 9, x 8, x 11, -x 10]

def dot (x y : Fin 12 → R) : R := ∑ i, x i * y i

def pp (x : Fin 12 → R) (i : Fin 12) : R :=
  dot x x * ff x i + (dot (ff x) (v2 x) - dot (ff x) (v1 x)) * v1 x i
    + (dot (ff x) (v3 x) - dot (ff x) (v2 x)) * v2 x i
    + (dot (ff x) (v1 x) - dot (ff x) (v3 x)) * v3 x i

lemma tangent (x : Fin 12 → R) : dot (pp x) x = 0 := by
  have h : ∀ t a b c : R,
      ∑ i, (t * ff x i + a * v1 x i + b * v2 x i + c * v3 x i) * x i = 0 := by
    intro t a b c
    simp [Fin.sum_univ_succ, ff, v1, v2, v3]
    ring
  exact h _ _ _ _

lemma normsq (x : Fin 12 → R) : dot (pp x) (pp x) = dot x x ^ 3 := by
  have h : ∀ t a b c : R,
      ∑ i, (t * ff x i + a * v1 x i + b * v2 x i + c * v3 x i) *
        (t * ff x i + a * v1 x i + b * v2 x i + c * v3 x i) =
      (t ^ 2 + a ^ 2 + b ^ 2 + c ^ 2) * dot x x + 2 * t * (a * dot (ff x) (v1 x)
        + b * dot (ff x) (v2 x) + c * dot (ff x) (v3 x)) := by
    intro t a b c
    simp [Fin.sum_univ_succ, ff, v1, v2, v3, dot]
    ring
  refine (h _ _ _ _).trans ?_
  ring

lemma scale (c : R) (x : Fin 12 → R) (i : Fin 12) : pp (fun j => c * x j) i = c ^ 3 * pp x i := by
  have e1 : ∀ i, ff (fun j => c * x j) i = c * ff x i := by
    intro i; fin_cases i <;> simp [ff]
  have e2 : ∀ i, v1 (fun j => c * x j) i = c * v1 x i := by
    intro i; fin_cases i <;> simp [v1]
  have e3 : ∀ i, v2 (fun j => c * x j) i = c * v2 x i := by
    intro i; fin_cases i <;> simp [v2]
  have e4 : ∀ i, v3 (fun j => c * x j) i = c * v3 x i := by
    intro i; fin_cases i <;> simp [v3]
  have d : ∀ u w : Fin 12 → R, ∑ i, c * u i * (c * w i) = c ^ 2 * ∑ i, u i * w i := by
    intro u w
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [pp, dot, e1, e2, e3, e4, d]
  ring

lemma map_pp {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 12 → R) (i : Fin 12) :
    f (pp x i) = pp (fun j => f (x j)) i := by
  have e1 : ∀ i, f (ff x i) = ff (fun j => f (x j)) i := by
    intro i; fin_cases i <;> simp [ff]
  have e2 : ∀ i, f (v1 x i) = v1 (fun j => f (x j)) i := by
    intro i; fin_cases i <;> simp [v1]
  have e3 : ∀ i, f (v2 x i) = v2 (fun j => f (x j)) i := by
    intro i; fin_cases i <;> simp [v2]
  have e4 : ∀ i, f (v3 x i) = v3 (fun j => f (x j)) i := by
    intro i; fin_cases i <;> simp [v3]
  simp only [pp, dot, map_add, map_sub, map_mul, map_sum, e1, e2, e3, e4]

end field

open MvPolynomial in
lemma hom_pp (i : Fin 12) :
    (pp (fun j => (X j : MvPolynomial (Fin 12) ℝ)) i).IsHomogeneous 3 := by
  have h0 : ∀ i, ((fun j => (X j : MvPolynomial (Fin 12) ℝ)) i).IsHomogeneous 1 :=
    fun i => isHomogeneous_X _ _
  have e1 : ∀ i, (ff (fun j => (X j : MvPolynomial (Fin 12) ℝ)) i).IsHomogeneous 1 := by
    intro i; fin_cases i <;> simp [ff, isHomogeneous_X, IsHomogeneous.neg]
  have e2 : ∀ i, (v1 (fun j => (X j : MvPolynomial (Fin 12) ℝ)) i).IsHomogeneous 1 := by
    intro i; fin_cases i <;> simp [v1, isHomogeneous_X, IsHomogeneous.neg]
  have e3 : ∀ i, (v2 (fun j => (X j : MvPolynomial (Fin 12) ℝ)) i).IsHomogeneous 1 := by
    intro i; fin_cases i <;> simp [v2, isHomogeneous_X, IsHomogeneous.neg]
  have e4 : ∀ i, (v3 (fun j => (X j : MvPolynomial (Fin 12) ℝ)) i).IsHomogeneous 1 := by
    intro i; fin_cases i <;> simp [v3, isHomogeneous_X, IsHomogeneous.neg]
  have d : ∀ u w : Fin 12 → MvPolynomial (Fin 12) ℝ, (∀ i, (u i).IsHomogeneous 1) →
      (∀ i, (w i).IsHomogeneous 1) → (dot u w).IsHomogeneous 2 := by
    intro u w hu hw
    exact IsHomogeneous.sum _ _ _ fun i _ => (hu i).mul (hw i)
  exact ((((d _ _ h0 h0).mul (e1 i)).add (((d _ _ e1 e3).sub (d _ _ e1 e2)).mul (e2 i))).add
    (((d _ _ e1 e4).sub (d _ _ e1 e3)).mul (e3 i))).add
    (((d _ _ e1 e2).sub (d _ _ e1 e4)).mul (e4 i))

/-- The counterexample on the unit sphere of `ℝ¹²`. -/
noncomputable def P (x : E 12) : E 12 := WithLp.toLp 2 (pp (fun j => x j))

lemma P_apply (x : E 12) (i : Fin 12) : P x i = pp (fun j => x j) i := rfl

lemma inner_dot (x y : E 12) : inner ℝ x y = dot (fun j => x j) (fun j => y j) := by
  simp only [PiLp.inner_apply, dot]
  exact Finset.sum_congr rfl fun i _ => by simp [mul_comm]

lemma P_cubic : IsCubic P := by
  refine ⟨fun i => pp (fun j => MvPolynomial.X j) i, hom_pp, fun x i => ?_⟩
  rw [map_pp, P_apply]
  simp

lemma P_unit : IsUnitField P := by
  intro x hx
  have h1 : dot (fun j => x j) (fun j => x j) = 1 := by
    rw [← inner_dot, real_inner_self_eq_norm_sq, hx]; norm_num
  constructor
  · have h2 : ‖P x‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_dot]
      exact (normsq _).trans (by rw [h1]; norm_num)
    nlinarith [norm_nonneg (P x)]
  · rw [inner_dot]
    exact tangent _

lemma P_smul (c : ℝ) (x : E 12) : P (c • x) = c ^ 3 • P x := by
  ext i
  exact scale c (fun j => x j) i

/-- The basis vector `e i` with integer coordinates. -/
def ee (i j : Fin 12) : ℤ := if j = i then 1 else 0

lemma lap_int : ∑ i : Fin 12, (pp (fun j => ee 0 j + ee i j) 0 + pp (fun j => ee 0 j - ee i j) 0
    - 2 * pp (ee 0) 0) = 4 := by
  decide +kernel

lemma not_wood : ¬ IsWood P := by
  rintro ⟨A, B, hA, hB, h⟩
  have hQ : ∀ x, P x = -(‖x‖ ^ 2) • A x + (2 * inner ℝ (A x) (B x)) • B x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have := P_smul 0 0
      simpa using this
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
    have h1 : ‖(‖x‖⁻¹ • x)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h2 := h _ h1
    have h3 : P x = ‖x‖ ^ 3 • P (‖x‖⁻¹ • x) := by
      rw [← P_smul, smul_smul, mul_inv_cancel₀ hn, one_smul]
    rw [h3, h2, h1]
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right, smul_add, smul_smul]
    congr 2 <;> field_simp
  have hw := wood_lap A B hA hB P hQ (EuclideanSpace.basisFun (Fin 12) ℝ 0)
  have hb : ∀ i j : Fin 12, EuclideanSpace.basisFun (Fin 12) ℝ i j = ((ee i j : ℤ) : ℝ) := by
    intro i j
    simp [ee]
  have hc : ∀ f : Fin 12 → ℤ, pp (fun j => ((f j : ℤ) : ℝ)) 0 = ((pp f 0 : ℤ) : ℝ) :=
    fun f => (map_pp (Int.castRingHom ℝ) f 0).symm
  have hi : ∀ v : E 12, inner ℝ v (EuclideanSpace.basisFun (Fin 12) ℝ 0) = v 0 := by
    intro v
    rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
    simp
  have key : ∀ i : Fin 12, inner ℝ (P (EuclideanSpace.basisFun (Fin 12) ℝ 0 +
      EuclideanSpace.basisFun (Fin 12) ℝ i) + P (EuclideanSpace.basisFun (Fin 12) ℝ 0 -
      EuclideanSpace.basisFun (Fin 12) ℝ i) - (2 : ℝ) • P (EuclideanSpace.basisFun (Fin 12) ℝ 0))
      (EuclideanSpace.basisFun (Fin 12) ℝ 0) =
      ((pp (fun j => ee 0 j + ee i j) 0 + pp (fun j => ee 0 j - ee i j) 0
        - 2 * pp (ee 0) 0 : ℤ) : ℝ) := by
    intro i
    rw [hi]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, P_apply, hb, smul_eq_mul]
    push_cast
    rw [← hc, ← hc, ← hc]
    push_cast
    rfl
  simp only [key] at hw
  rw [← Int.cast_sum, lap_int] at hw
  norm_num at hw

end OMA.P_mo_405202_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_405202_c2.main) := by
  intro h
  exact OMA.P_mo_405202_c2.not_wood (h 12 (by norm_num) (by decide) (by norm_num) (by norm_num)
    (by norm_num) _ OMA.P_mo_405202_c2.P_cubic OMA.P_mo_405202_c2.P_unit)
