import OMAStatements.S_mo_140892
import Mathlib

section

open OMA.S_mo_140892 SkewPolynomial Matrix

private lemma X_mul_embedPow {K : Type*} [Field K] (σ : K ≃+* K) (m : ℕ) (hord : orderOf σ = m)
    (p : Polynomial K) :
    letI := actionOfAut σ
    X * embedPow σ m hord p = embedPow σ m hord (p.map σ.toRingHom) * X := by
  let _ := actionOfAut σ
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.map_add, map_add, mul_add, add_mul, ihp, ihq]
  | monomial n a =>
    simp [embedPow, CRingHom_eq_C, ← pow_mul, C_mul_X_pow_eq_monomial]
    rfl

theorem OMA.solution : type_of% @OMA.S_mo_140892.main := by
  intro K _ σ m hm hord
  let _ := actionOfAut σ
  let _ := leftModule σ m hord
  intro f
  unfold OMA.S_mo_140892.norm
  generalize powerBasis σ m hm hord = b
  let A := LinearMap.toMatrix b b (rightMul σ m hord f)
  let σB := Polynomial.mapRingHom σ.toRingHom
  let P := b.toMatrix fun k => X * b k
  have key : ∀ u, ⇑(b.repr (X * u)) = P *ᵥ fun k => σB (b.repr u k) := by
    intro u
    have h : ∀ (c : Polynomial K) (v : SkewPolynomial K), X * (c • v) = σB c • (X * v) := by
      intro c v
      change X * (embedPow σ m hord c * v) = embedPow σ m hord (σB c) * (X * v)
      rw [← mul_assoc, X_mul_embedPow, mul_assoc]
      rfl
    conv_lhs => rw [← b.sum_repr u, Finset.mul_sum]
    ext i
    simp [h, mulVec, dotProduct, P, Module.Basis.toMatrix_apply, mul_comm]
  have hmat : P * A.map σB = A * P := by
    refine Matrix.ext fun i j => ?_
    have h2 := congrFun (LinearMap.toMatrix_mulVec_repr b b (rightMul σ m hord f) (X * b j)) i
    rw [show rightMul σ m hord f (X * b j) = X * (b j * f) from mul_assoc _ _ _,
      key (b j * f)] at h2
    simp only [mulVec, dotProduct, LinearMap.toMatrix_apply] at h2
    simp only [A, mul_apply, map_apply, LinearMap.toMatrix_apply]
    exact h2.symm
  have hP : P.det ≠ 0 := by
    intro h
    obtain ⟨v, hv0, hv⟩ := exists_vecMul_eq_zero_iff.2 h
    refine hv0 (funext fun i => ?_)
    have hu : X * (X ^ (m - 1) * b i) = (Polynomial.X : Polynomial K) • b i := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm]
      change _ = embedPow σ m hord Polynomial.X * b i
      simp [embedPow]
    have := congrArg (v ⬝ᵥ ·) (key (X ^ (m - 1) * b i))
    simpa [hu, dotProduct_mulVec, hv, Finsupp.single_eq_pi_single, Polynomial.X_ne_zero] using this
  have hdet := congrArg det hmat
  rw [det_mul, det_mul, mul_comm A.det, ← σB.mapMatrix_apply, ← σB.map_det] at hdet
  have hmap : A.det.map σ.toRingHom = A.det := mul_left_cancel₀ hP hdet
  refine ⟨fun k => by simpa [A] using congrArg (·.coeff k) hmap, ?_⟩
  change embedPow σ m hord A.det ∈ _
  rw [Subring.mem_center_iff]
  intro u
  induction u using SkewPolynomial.induction with
  | h0 => simp
  | ha d a q _ _ ih =>
    have hX : Commute X (embedPow σ m hord A.det) := by
      rw [commute_iff_eq, X_mul_embedPow, hmap]
    have hC : Commute (C a) (embedPow σ m hord A.det) := by
      simpa [embedPow, CRingHom_eq_C] using
        (Commute.all (Polynomial.C a) A.det).map (embedPow σ m hord)
    rw [add_mul, mul_add, ih, ← C_mul_X_pow_eq_monomial, (hC.mul_left (hX.pow_left d)).eq]

end
