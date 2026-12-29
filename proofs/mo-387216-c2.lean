import OMAStatements.S_mo_387216_c2

namespace OMA.P_mo_387216_c2
open OMA.S_mo_387216_c2

lemma tensor_mul {n : ℕ} (A B : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor A * tensor B = tensor (fun j => A j * B j) := by
  ext x y
  simp only [tensor, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib.symm

lemma tensor_smul {n : ℕ} (c : Fin n → ℂ) (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensor (fun j => c j • A j) = (∏ j, c j) • tensor A := by
  ext x y
  simp [tensor, Finset.prod_mul_distrib]

lemma trace_tensor {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (tensor A).trace = ∏ j, (A j).trace := by
  simp only [tensor, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- The phase at one site. -/
noncomputable def ph (p q : Pauli) : ℂ :=
  (if (p = .X ∧ q = .Y) ∨ (p = .Y ∧ q = .Z) ∨ (p = .Z ∧ q = .X) then Complex.I else 1) *
  (if (q = .X ∧ p = .Y) ∨ (q = .Y ∧ p = .Z) ∨ (q = .Z ∧ p = .X) then -Complex.I else 1)

lemma mat_mul (p q : Pauli) : p.mat * q.mat = ph p q • (p.letterMul q).mat := by
  cases p <;> cases q <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [ph, Pauli.mat, Pauli.letterMul, Matrix.mul_apply, Fin.sum_univ_two]

lemma mat_sq (p : Pauli) : p.mat * p.mat = 1 := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Pauli.mat, Matrix.mul_apply, Fin.sum_univ_two]

lemma trace_ne (p q : Pauli) (h : p ≠ q) : (p.mat * q.mat).trace = 0 := by
  cases p <;> cases q <;> first
    | exact absurd rfl h
    | simp [Pauli.mat, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

lemma prod_ph {n : ℕ} (P Q : Fin n → Pauli) :
    ∏ j, ph (P j) (Q j) =
      Complex.I ^ cyclicSites P Q * (-Complex.I) ^ cyclicSites Q P := by
  simp only [ph, Finset.prod_mul_distrib, cyclicSites]
  simp [Finset.prod_ite]

lemma string_mul {n : ℕ} (P Q : Fin n → Pauli) : stringMat P * stringMat Q =
    (Complex.I ^ cyclicSites P Q * (-Complex.I) ^ cyclicSites Q P) •
      stringMat (fun j => (P j).letterMul (Q j)) := by
  rw [← prod_ph, stringMat, stringMat, tensor_mul, stringMat, ← tensor_smul]
  congr 1
  funext j
  exact mat_mul _ _

lemma trace_self {n : ℕ} (R : Fin n → Pauli) :
    (stringMat R * stringMat R).trace = 2 ^ n := by
  rw [stringMat, tensor_mul, trace_tensor]
  simp [mat_sq, Matrix.trace_one]

lemma unique {n : ℕ} (R T : Fin n → Pauli) (c d : ℂ) (hc : c ≠ 0)
    (h : c • stringMat R = d • stringMat T) : T = R ∧ d = c := by
  have h2 : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have h1 := congrArg (fun M => (M * stringMat R).trace) h
  simp only [Matrix.smul_mul, Matrix.trace_smul, trace_self, smul_eq_mul] at h1
  have hT : T = R := by
    by_contra hne
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have h0 : (stringMat T * stringMat R).trace = 0 := by
      rw [stringMat, stringMat, tensor_mul, trace_tensor]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (trace_ne _ _ hj)
    rw [h0, mul_zero] at h1
    exact (mul_ne_zero hc h2) h1
  subst hT
  rw [trace_self] at h1
  exact ⟨rfl, (mul_right_cancel₀ h2 h1).symm⟩

lemma phase_ne {a b : ℕ} : Complex.I ^ a * (-Complex.I) ^ b ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))

end OMA.P_mo_387216_c2

open OMA.S_mo_387216_c2 OMA.P_mo_387216_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_387216_c2.main := by
  intro n P Q
  refine ⟨fun c R => ⟨fun h => ?_, ?_⟩, fun k => ?_⟩
  · rw [string_mul] at h
    exact unique _ _ _ _ phase_ne h
  · rintro ⟨rfl, rfl⟩
    exact string_mul P Q
  · have e : tensor (fun j => (P j).mat * (Q j).mat) = stringMat P * stringMat Q :=
      (tensor_mul _ _).symm
    rw [e, string_mul, smul_smul]
    constructor
    · intro h
      have h3 := (unique _ _ _ _ phase_ne h).2
      exact mul_right_cancel₀ phase_ne (h3.trans (one_mul _).symm)
    · rintro rfl
      rw [one_mul]
