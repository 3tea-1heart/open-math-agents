import OMAStatements.S_mo_499840_c2

namespace OMA.P_mo_499840_c2

open Matrix OMA.S_mo_499840_c2

abbrev MR := Matrix (Fin 4) (Fin 4) ℝ
abbrev MC := Matrix (Fin 4) (Fin 4) ℂ

/-- a real matrix as a complex matrix -/
def toC (M : MR) : MC := M.map Complex.ofReal

lemma toC_mul (A B : MR) : toC (A * B) = toC A * toC B := by
  ext i j; simp [toC, Matrix.mul_apply]

lemma toC_add (A B : MR) : toC (A + B) = toC A + toC B := by
  ext i j; simp [toC]

lemma toC_smul (t : ℝ) (A : MR) : toC (t • A) = (t : ℂ) • toC A := by
  ext i j; simp [toC]

lemma toC_zero : toC 0 = 0 := by
  ext i j; simp [toC]

lemma toC_split {A B C D : MR}
    (h : toC A + Complex.I • toC B = toC C + Complex.I • toC D) : A = C ∧ B = D := by
  constructor
  · ext i j
    have := congrArg Complex.re (congrFun (congrFun h i) j)
    simpa [toC] using this
  · ext i j
    have := congrArg Complex.im (congrFun (congrFun h i) j)
    simpa [toC] using this

lemma toC_inj {A B : MR} (h : toC A = toC B) : A = B :=
  (toC_split (A := A) (B := 0) (C := B) (D := 0) (by rw [h])).1

lemma toC_eq_smul {A K : MR} {z : ℂ} (h : toC A = z • toC K) : A = z.re • K := by
  ext i j
  have := congrArg Complex.re (congrFun (congrFun h i) j)
  simpa [toC] using this

lemma mem_cx {h : Submodule ℝ MR} {M : MC} :
    M ∈ cx h ↔ ∃ A ∈ h, ∃ B ∈ h, M = toC A + Complex.I • toC B := by
  constructor
  · intro hM
    unfold cx at hM
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact ⟨A, hA, 0, h.zero_mem, by simp [toC_zero]; rfl⟩
    | zero => exact ⟨0, h.zero_mem, 0, h.zero_mem, by simp [toC_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨A, hA, B, hB, rfl⟩ := hx
      obtain ⟨A', hA', B', hB', rfl⟩ := hy
      refine ⟨A + A', h.add_mem hA hA', B + B', h.add_mem hB hB', ?_⟩
      rw [toC_add, toC_add, smul_add]; abel
    | smul z x _ hx =>
      obtain ⟨A, hA, B, hB, rfl⟩ := hx
      refine ⟨z.re • A - z.im • B, h.sub_mem (h.smul_mem _ hA) (h.smul_mem _ hB),
        z.re • B + z.im • A, h.add_mem (h.smul_mem _ hB) (h.smul_mem _ hA), ?_⟩
      ext i j
      apply Complex.ext <;> simp [toC] <;> ring
  · rintro ⟨A, hA, B, hB, rfl⟩
    have key : ∀ A ∈ h, toC A ∈ cx h := fun A hA => Submodule.subset_span ⟨A, hA, rfl⟩
    exact (cx h).add_mem (key A hA) ((cx h).smul_mem _ (key B hB))

lemma toC_mem {h : Submodule ℝ MR} {A : MR} (hA : A ∈ h) : toC A ∈ cx h :=
  Submodule.subset_span ⟨A, hA, rfl⟩

lemma mem_of_toC {h : Submodule ℝ MR} {A : MR} (hA : toC A ∈ cx h) : A ∈ h := by
  obtain ⟨B, hB, C, hC, e⟩ := mem_cx.1 hA
  have := (toC_split (A := A) (B := 0) (C := B) (D := C) (by rw [← e]; simp [toC_zero])).1
  rwa [this]

/-! ### conjugacy -/

section conj
variable {K : Type} [Field K]

lemma conj_of {U V : Submodule K (Matrix (Fin 4) (Fin 4) K)} (P Q : Matrix (Fin 4) (Fin 4) K)
    (hPQ : P * Q = 1) (h1 : ∀ M ∈ U, P * M * Q ∈ V) (h2 : ∀ N ∈ V, Q * N * P ∈ U) :
    Conj U V := by
  have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
  refine ⟨⟨P, Q, hPQ, hQP⟩, fun M => ⟨h1 M, fun hM => ?_⟩⟩
  have := h2 _ hM
  have e : Q * (P * M * Q) * P = M := by
    calc Q * (P * M * Q) * P = (Q * P) * M * (Q * P) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hQP]; simp
  change Q * (P * M * Q) * P ∈ U at this
  rwa [e] at this

lemma conj_iff {U V : Submodule K (Matrix (Fin 4) (Fin 4) K)} : Conj U V ↔
    ∃ P Q : Matrix (Fin 4) (Fin 4) K, P * Q = 1 ∧ Q * P = 1 ∧ (∀ M ∈ U, P * M * Q ∈ V) ∧
      ∀ N ∈ V, Q * N * P ∈ U := by
  constructor
  · rintro ⟨P, hP⟩
    have a1 : (P : Matrix (Fin 4) (Fin 4) K) * ((P⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) = 1 :=
      P.mul_inv
    have a2 : ((P⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) * (P : Matrix (Fin 4) (Fin 4) K) = 1 :=
      P.inv_mul
    refine ⟨_, _, a1, a2, fun M hM => (hP M).1 hM, fun N hN => (hP _).2 ?_⟩
    generalize ((P⁻¹ : GL (Fin 4) K) : Matrix (Fin 4) (Fin 4) K) = Q at *
    generalize (P : Matrix (Fin 4) (Fin 4) K) = P' at *
    have e : P' * (Q * N * P') * Q = N := by
      calc P' * (Q * N * P') * Q = (P' * Q) * N * (P' * Q) := by simp only [Matrix.mul_assoc]
        _ = N := by rw [a1]; simp
    rwa [e]
  · rintro ⟨P, Q, h, _, h1, h2⟩
    exact conj_of P Q h h1 h2

lemma conj_refl (U : Submodule K (Matrix (Fin 4) (Fin 4) K)) : Conj U U :=
  conj_of 1 1 (by simp) (by simp) (by simp)

lemma conj_symm {U V : Submodule K (Matrix (Fin 4) (Fin 4) K)} (h : Conj U V) : Conj V U := by
  obtain ⟨P, Q, _, h', h1, h2⟩ := conj_iff.1 h
  exact conj_of Q P h' h2 h1

lemma conj_trans {U V W : Submodule K (Matrix (Fin 4) (Fin 4) K)} (h : Conj U V) (h' : Conj V W) :
    Conj U W := by
  obtain ⟨P, Q, a, _, h1, h2⟩ := conj_iff.1 h
  obtain ⟨P', Q', a', _, h1', h2'⟩ := conj_iff.1 h'
  refine conj_of (P' * P) (Q * Q') ?_ ?_ ?_
  · calc P' * P * (Q * Q') = P' * (P * Q) * Q' := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [a]; simpa using a'
  · intro M hM
    have := h1' _ (h1 M hM)
    simpa only [Matrix.mul_assoc] using this
  · intro M hM
    have := h2 _ (h2' M hM)
    simpa only [Matrix.mul_assoc] using this

end conj

/-! ### the two model algebras are real forms -/

lemma form_g : IsRealForm (g ℝ) := by
  have e : cx (g ℝ) = g ℂ := by
    ext M
    rw [mem_cx]
    constructor
    · rintro ⟨_, ⟨a, b, c, rfl⟩, _, ⟨a', b', c', rfl⟩, rfl⟩
      refine ⟨a + Complex.I * a', b + Complex.I * b', c + Complex.I * c', ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [toC]
    · rintro ⟨a, b, c, rfl⟩
      refine ⟨_, ⟨a.re, b.re, c.re, rfl⟩, _, ⟨a.im, b.im, c.im, rfl⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [toC, Complex.ext_iff]
  unfold IsRealForm
  rw [e]
  exact conj_refl _

lemma form_g₁ : IsRealForm (g₁ ℝ) := by
  have e : cx (g₁ ℝ) = g₁ ℂ := by
    ext M
    rw [mem_cx]
    constructor
    · rintro ⟨_, ⟨a, b, c, rfl⟩, _, ⟨a', b', c', rfl⟩, rfl⟩
      refine ⟨a + Complex.I * a', b + Complex.I * b', c + Complex.I * c', ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [toC]
    · rintro ⟨a, b, c, rfl⟩
      refine ⟨_, ⟨a.re, b.re, c.re, rfl⟩, _, ⟨a.im, b.im, c.im, rfl⟩, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [toC, Complex.ext_iff]
  unfold IsRealForm
  rw [e]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  refine conj_of
    !![1, 0, 0, 0; 0, 1/2, 1/2, 0; 0, -Complex.I/2, Complex.I/2, 0; 0, 0, 0, 1/2]
    !![1, 0, 0, 0; 0, 1, Complex.I, 0; 0, 1, -Complex.I, 0; 0, 0, 0, 2] ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> grind
  · rintro _ ⟨a, b, c, rfl⟩
    refine ⟨a + b, Complex.I * (a - b), 2 * c, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> grind
  · rintro _ ⟨a, b, c, rfl⟩
    refine ⟨(a - Complex.I * b) / 2, (a + Complex.I * b) / 2, c / 2, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four] <;> grind

/-! ### they are not conjugate over the reals -/

lemma not_conj : ¬ Conj (g ℝ) (g₁ ℝ) := by
  intro h
  obtain ⟨P, Q, hPQ, hQP, h1, h2⟩ := conj_iff.1 h
  have sq0 : ∀ N ∈ g ℝ, N * N = 0 → ∃ c : ℝ, N = !![0, 0, 0, c; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    rintro _ ⟨a, b, c, rfl⟩ h
    have := congrFun (congrFun h 0) 3
    simp [Matrix.mul_apply, Fin.sum_univ_four] at this
    have ha : a = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    have hb : b = 0 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
    exact ⟨c, by rw [ha, hb]⟩
  have m : ∀ N N' : MR, (Q * N * P) * (Q * N' * P) = Q * (N * N') * P := by
    intro N N'
    calc (Q * N * P) * (Q * N' * P) = Q * N * (P * Q) * N' * P := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hPQ]; simp only [Matrix.mul_assoc, Matrix.one_mul]
  let N1 : MR := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
  let N2 : MR := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]
  have hN1 : N1 ∈ g₁ ℝ := ⟨1, 0, 0, rfl⟩
  have hN2 : N2 ∈ g₁ ℝ := ⟨0, 1, 0, rfl⟩
  have s1 : N1 * N1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N1, Matrix.mul_apply, Fin.sum_univ_four]
  have s2 : N2 * N2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [N2, Matrix.mul_apply, Fin.sum_univ_four]
  obtain ⟨c, hc⟩ := sq0 _ (h2 _ hN1) (by rw [m, s1]; simp)
  obtain ⟨d, hd⟩ := sq0 _ (h2 _ hN2) (by rw [m, s2]; simp)
  have z : Q * (N1 * N2) * P = 0 := by
    rw [← m, hc, hd]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  have z' : N1 * N2 = 0 := by
    calc N1 * N2 = (P * Q) * (N1 * N2) * (P * Q) := by rw [hPQ]; simp
      _ = P * (Q * (N1 * N2) * P) * Q := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z]; simp
  have := congrFun (congrFun z' 0) 3
  simp [N1, N2, Matrix.mul_apply, Fin.sum_univ_four] at this

/-! ### framing -/

/-- A framed space of matrices is conjugate to its model. -/
lemma frame (h V : Submodule ℝ MR) (p q : ℝ) (hpq : p * p - q * q ≠ 0)
    (Y1 Y2 K : MR) (h1 : Y1 ∈ h) (h2 : Y2 ∈ h) (hK : K ∈ h) (hK0 : K ≠ 0)
    (e11 : Y1 * Y1 = p • K) (e22 : Y2 * Y2 = p • K) (e12 : Y1 * Y2 = q • K) (e21 : Y2 * Y1 = q • K)
    (e1 : Y1 * K = 0) (e2 : Y2 * K = 0) (eK1 : K * Y1 = 0) (eK2 : K * Y2 = 0) (eKK : K * K = 0)
    (hs : ∀ M ∈ h, ∃ a b c : ℝ, M = a • Y1 + b • Y2 + c • K)
    (hV : ∀ N : MR, N ∈ V ↔ ∃ a b c : ℝ,
      N = !![0, p * a + q * b, q * a + p * b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0]) :
    Conj h V := by
  obtain ⟨f, hf⟩ : ∃ f : Fin 4 → ℝ, K *ᵥ f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hK0 (Matrix.ext_of_mulVec_single fun i => by rw [hcon, Matrix.zero_mulVec])
  have m : ∀ A B : MR, A *ᵥ (B *ᵥ f) = (A * B) *ᵥ f := fun A B => Matrix.mulVec_mulVec _ _ _
  let S : MR := Matrix.of fun i j => (![K *ᵥ f, Y1 *ᵥ f, Y2 *ᵥ f, f] : Fin 4 → Fin 4 → ℝ) j i
  have Sv : ∀ v : Fin 4 → ℝ,
      S *ᵥ v = v 0 • (K *ᵥ f) + v 1 • (Y1 *ᵥ f) + v 2 • (Y2 *ᵥ f) + v 3 • f := by
    intro v; ext i
    simp [S, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring
  have hdet : S.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [Sv] at hv0
    have k : ∀ A : MR, v 0 • (A *ᵥ (K *ᵥ f)) + v 1 • (A *ᵥ (Y1 *ᵥ f)) + v 2 • (A *ᵥ (Y2 *ᵥ f))
        + v 3 • (A *ᵥ f) = 0 := by
      intro A
      have := congrArg (fun w => A *ᵥ w) hv0
      simpa only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_zero] using this
    have v3 : v 3 = 0 := by
      have := k K
      simp only [m, eKK, eK1, eK2, Matrix.zero_mulVec, smul_zero, zero_add] at this
      exact (smul_eq_zero.1 this).resolve_right hf
    have r1 : p * v 1 + q * v 2 = 0 := by
      have := k Y1
      simp only [m, e1, e11, e12, v3, Matrix.zero_mulVec, smul_zero, zero_add, zero_smul, add_zero,
        Matrix.smul_mulVec, smul_smul, ← add_smul] at this
      have := (smul_eq_zero.1 this).resolve_right hf
      linarith
    have r2 : q * v 1 + p * v 2 = 0 := by
      have := k Y2
      simp only [m, e2, e21, e22, v3, Matrix.zero_mulVec, smul_zero, zero_add, zero_smul, add_zero,
        Matrix.smul_mulVec, smul_smul, ← add_smul] at this
      have := (smul_eq_zero.1 this).resolve_right hf
      linarith
    have v1 : v 1 = 0 := by
      have : (p * p - q * q) * v 1 = 0 := by linear_combination p * r1 - q * r2
      exact (mul_eq_zero.1 this).resolve_left hpq
    have v2 : v 2 = 0 := by
      have : (p * p - q * q) * v 2 = 0 := by linear_combination p * r2 - q * r1
      exact (mul_eq_zero.1 this).resolve_left hpq
    have v0 : v 0 = 0 := by
      rw [v1, v2, v3] at hv0
      simp only [zero_smul, add_zero] at hv0
      exact (smul_eq_zero.1 hv0).resolve_right hf
    apply hv
    ext i; fin_cases i <;> simp [v0, v1, v2, v3]
  have hu : IsUnit S.det := isUnit_iff_ne_zero.2 hdet
  have i1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul _ hu
  have i2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu
  have key : ∀ a b c : ℝ, (a • Y1 + b • Y2 + c • K) * S =
      S * !![0, p * a + q * b, q * a + p * b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] := by
    intro a b c
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Sv, Sv]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, m, Matrix.add_mul, Matrix.smul_mul,
      Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec, smul_zero, e11, e12, e21, e22, e1, e2, eK1, eK2, eKK]
    fin_cases j <;> ext i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring
  refine conj_of S⁻¹ S i1 ?_ ?_
  · intro M hM
    obtain ⟨a, b, c, rfl⟩ := hs M hM
    refine (hV _).2 ⟨a, b, c, ?_⟩
    rw [Matrix.mul_assoc, key, ← Matrix.mul_assoc, i1, Matrix.one_mul]
  · intro N hN
    obtain ⟨a, b, c, rfl⟩ := (hV N).1 hN
    rw [← key, Matrix.mul_assoc, i2, Matrix.mul_one]
    exact h.add_mem (h.add_mem (h.smul_mem _ h1) (h.smul_mem _ h2)) (h.smul_mem _ hK)

/-! ### the classification -/

/-- If all squares vanish in a set of real matrices closed under sums, squares of its complex
combinations vanish. -/
lemma sq_zero {A B : MR} (hA : A * A = 0) (hB : B * B = 0) (hAB : (A + B) * (A + B) = 0) :
    (toC A + Complex.I • toC B) * (toC A + Complex.I • toC B) = 0 := by
  have c : A * B + B * A = 0 := by
    have : (A + B) * (A + B) = A * A + (A * B + B * A) + B * B := by noncomm_ring
    rw [hAB, hA, hB] at this
    simpa using this.symm
  have c' : toC A * toC B + toC B * toC A = 0 := by
    rw [← toC_mul, ← toC_mul, ← toC_add, c, toC_zero]
  have a' : toC A * toC A = 0 := by rw [← toC_mul, hA, toC_zero]
  have b' : toC B * toC B = 0 := by rw [← toC_mul, hB, toC_zero]
  calc _ = toC A * toC A + Complex.I • (toC A * toC B + toC B * toC A)
        + (Complex.I * Complex.I) • (toC B * toC B) := by
        simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
          smul_smul]
        abel
    _ = 0 := by rw [a', b', c']; simp

lemma classify (h : Submodule ℝ MR) (hh : IsRealForm h) : Conj h (g ℝ) ∨ Conj h (g₁ ℝ) := by
  obtain ⟨P, Q, hPQ, hQP, h1, h2⟩ := conj_iff.1 hh
  -- coordinates on the complexification
  let φ : ℂ → ℂ → ℂ → MC := fun a b c =>
    Q * !![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] * P
  have φmem : ∀ a b c, φ a b c ∈ cx h := fun a b c => h2 _ ⟨a, b, c, rfl⟩
  have φsurj : ∀ M ∈ cx h, ∃ a b c, M = φ a b c := by
    intro M hM
    obtain ⟨a, b, c, e⟩ := h1 M hM
    refine ⟨a, b, c, ?_⟩
    change M = Q * _ * P
    rw [← e]
    calc M = (Q * P) * M * (Q * P) := by rw [hQP]; simp
      _ = _ := by simp only [Matrix.mul_assoc]
  let E : MC := φ 0 0 1
  have φmul : ∀ a b c a' b' c', φ a b c * φ a' b' c' = (a * a' + b * b') • E := by
    intro a b c a' b' c'
    calc φ a b c * φ a' b' c' = Q * (!![0, a, b, c; 0, 0, 0, a; 0, 0, 0, b; 0, 0, 0, 0] * (P * Q) *
          !![0, a', b', c'; 0, 0, 0, a'; 0, 0, 0, b'; 0, 0, 0, 0]) * P := by
          simp only [φ, Matrix.mul_assoc]
      _ = Q * ((a * a' + b * b') • !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]) * P := by
          rw [hPQ, Matrix.mul_one]
          congr 2
          ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
      _ = _ := by simp only [E, φ, Matrix.mul_smul, Matrix.smul_mul]
  have φE : ∀ c, φ 0 0 c = c • E := by
    intro c
    have e : !![0, 0, 0, c; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] =
        c • !![(0:ℂ), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    change Q * _ * P = c • (Q * _ * P)
    rw [e, Matrix.mul_smul, Matrix.smul_mul]
  have E0 : E ≠ 0 := by
    intro h0
    have : !![(0:ℂ), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] = 0 := by
      calc _ = (P * Q) * !![(0:ℂ), 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] * (P * Q) := by
            rw [hPQ]; simp
        _ = P * E * Q := by simp only [E, φ, Matrix.mul_assoc]
        _ = 0 := by rw [h0]; simp
    have := congrFun (congrFun this 0) 3
    simp at this
  have Eφ : ∀ a b c, E * φ a b c = 0 := fun a b c => by
    change φ 0 0 1 * _ = 0
    rw [φmul]; simp
  have φE' : ∀ a b c, φ a b c * E = 0 := fun a b c => by
    change _ * φ 0 0 1 = 0
    rw [φmul]; simp
  -- step 1
  obtain ⟨X1, hX1, hX1s⟩ : ∃ X ∈ h, X * X ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨A, hA, B, hB, e⟩ := mem_cx.1 (φmem 1 0 0)
    have := sq_zero (hcon A hA) (hcon B hB) (hcon _ (h.add_mem hA hB))
    rw [← e, φmul] at this
    simp [E0] at this
  obtain ⟨a1, b1, c1, x1⟩ := φsurj _ (toC_mem hX1)
  have K1 : toC (X1 * X1) = (a1 * a1 + b1 * b1) • E := by rw [toC_mul, x1, φmul]
  have n1 : a1 * a1 + b1 * b1 ≠ 0 := by
    intro h0
    rw [h0, zero_smul, ← toC_zero] at K1
    exact hX1s (toC_inj K1)
  -- step 2
  obtain ⟨X2, hX2, hX12, hX2s⟩ : ∃ X ∈ h, X1 * X = 0 ∧ X * X ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨A, hA, B, hB, e⟩ := mem_cx.1 (φmem (-b1) a1 0)
    have z : toC X1 * φ (-b1) a1 0 = 0 := by
      rw [x1, φmul]
      have : a1 * -b1 + b1 * a1 = 0 := by ring
      rw [this, zero_smul]
    rw [e, Matrix.mul_add, Matrix.mul_smul, ← toC_mul, ← toC_mul] at z
    obtain ⟨zA, zB⟩ := toC_split (A := X1 * A) (B := X1 * B) (C := 0) (D := 0)
      (by rw [z]; simp [toC_zero])
    have := sq_zero (hcon A hA zA) (hcon B hB zB)
      (hcon _ (h.add_mem hA hB) (by rw [Matrix.mul_add, zA, zB, add_zero]))
    rw [← e, φmul] at this
    rcases smul_eq_zero.1 this with h0 | h0
    · exact n1 (by linear_combination h0)
    · exact E0 h0
  obtain ⟨a2, b2, c2, x2⟩ := φsurj _ (toC_mem hX2)
  have n2 : a2 * a2 + b2 * b2 ≠ 0 := by
    intro h0
    have K2 : toC (X2 * X2) = (a2 * a2 + b2 * b2) • E := by rw [toC_mul, x2, φmul]
    rw [h0, zero_smul, ← toC_zero] at K2
    exact hX2s (toC_inj K2)
  have n12 : a1 * a2 + b1 * b2 = 0 := by
    have : toC (X1 * X2) = (a1 * a2 + b1 * b2) • E := by rw [toC_mul, x1, x2, φmul]
    rw [hX12, toC_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_right E0
  -- multiples of E
  have mulK : ∀ (A : MR) (z : ℂ), toC A = z • E → ∃ r : ℝ, A = r • (X1 * X1) := by
    intro A z e
    refine ⟨_, toC_eq_smul (z := z / (a1 * a1 + b1 * b1)) ?_⟩
    rw [K1, smul_smul, div_mul_cancel₀ _ n1, e]
  have prodK : ∀ A ∈ h, ∀ B ∈ h, ∃ r : ℝ, A * B = r • (X1 * X1) := by
    intro A hA B hB
    obtain ⟨a, b, c, e⟩ := φsurj _ (toC_mem hA)
    obtain ⟨a', b', c', e'⟩ := φsurj _ (toC_mem hB)
    exact mulK _ _ (by rw [toC_mul, e, e', φmul])
  have hK : X1 * X1 ∈ h := by
    apply mem_of_toC
    rw [K1, ← φE]
    exact φmem _ _ _
  have Kl : ∀ A ∈ h, X1 * X1 * A = 0 := by
    intro A hA
    obtain ⟨a, b, c, e⟩ := φsurj _ (toC_mem hA)
    apply toC_inj
    rw [toC_mul, K1, e, Matrix.smul_mul, Eφ, smul_zero, toC_zero]
  have Kr : ∀ A ∈ h, A * (X1 * X1) = 0 := by
    intro A hA
    obtain ⟨a, b, c, e⟩ := φsurj _ (toC_mem hA)
    apply toC_inj
    rw [toC_mul, K1, e, Matrix.mul_smul, φE', smul_zero, toC_zero]
  have hX21 : X2 * X1 = 0 := by
    apply toC_inj
    rw [toC_mul, x1, x2, φmul, toC_zero]
    have : a2 * a1 + b2 * b1 = 0 := by linear_combination n12
    rw [this, zero_smul]
  obtain ⟨t, ht⟩ := prodK X2 hX2 X2 hX2
  have t0 : t ≠ 0 := by
    rintro rfl
    exact hX2s (by rw [ht, zero_smul])
  -- step 3
  have span : ∀ M ∈ h, ∃ a b c : ℝ, M = a • X1 + b • X2 + c • (X1 * X1) := by
    intro M hM
    obtain ⟨α, hα⟩ := prodK M hM X1 hX1
    obtain ⟨γ, hγ⟩ := prodK M hM X2 hX2
    have hR : M - α • X1 - (γ / t) • X2 ∈ h :=
      h.sub_mem (h.sub_mem hM (h.smul_mem _ hX1)) (h.smul_mem _ hX2)
    obtain ⟨a, b, c, e⟩ := φsurj _ (toC_mem hR)
    have R1 : (M - α • X1 - (γ / t) • X2) * X1 = 0 := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hα, hX21]; simp
    have R2 : (M - α • X1 - (γ / t) • X2) * X2 = 0 := by
      rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hγ, hX12, ht, smul_smul,
        div_mul_cancel₀ _ t0]; simp
    have r1 : a * a1 + b * b1 = 0 := by
      have := congrArg toC R1
      rw [toC_mul, e, x1, φmul, toC_zero] at this
      exact (smul_eq_zero.1 this).resolve_right E0
    have r2 : a * a2 + b * b2 = 0 := by
      have := congrArg toC R2
      rw [toC_mul, e, x2, φmul, toC_zero] at this
      exact (smul_eq_zero.1 this).resolve_right E0
    have D : a1 * b2 - a2 * b1 ≠ 0 := by
      intro h0
      apply mul_ne_zero n1 n2
      linear_combination (a1 * b2 - a2 * b1) * h0 + (a1 * a2 + b1 * b2) * n12
    have a0 : a = 0 := by
      have : (a1 * b2 - a2 * b1) * a = 0 := by linear_combination b2 * r1 - b1 * r2
      exact (mul_eq_zero.1 this).resolve_left D
    have b0 : b = 0 := by
      have : (a1 * b2 - a2 * b1) * b = 0 := by linear_combination a1 * r2 - a2 * r1
      exact (mul_eq_zero.1 this).resolve_left D
    rw [a0, b0, φE] at e
    obtain ⟨r, hr⟩ := mulK _ _ e
    exact ⟨α, γ / t, r, by rw [← hr]; abel⟩
  -- step 4: normalise
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, s ≠ 0 ∧ (s * s * t = 1 ∨ s * s * t = -1) := by
    have hp : 0 < |t| := abs_pos.2 t0
    refine ⟨(√|t|)⁻¹, inv_ne_zero (Real.sqrt_ne_zero'.2 hp), ?_⟩
    rw [← mul_inv, Real.mul_self_sqrt hp.le]
    rcases lt_or_gt_of_ne t0 with h0 | h0
    · right; rw [abs_of_neg h0]; field_simp
    · left; rw [abs_of_pos h0]; field_simp
  have hZ : s • X2 ∈ h := h.smul_mem _ hX2
  have Z2 : (s • X2) * (s • X2) = (s * s * t) • (X1 * X1) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ht, smul_smul, smul_smul]
  have Z12 : X1 * (s • X2) = 0 := by rw [Matrix.mul_smul, hX12, smul_zero]
  have Z21 : (s • X2) * X1 = 0 := by rw [Matrix.smul_mul, hX21, smul_zero]
  have spanZ : ∀ M ∈ h, ∃ a b c : ℝ, M = a • X1 + b • (s • X2) + c • (X1 * X1) := by
    intro M hM
    obtain ⟨a, b, c, e⟩ := span M hM
    exact ⟨a, b / s, c, by rw [smul_smul, div_mul_cancel₀ _ s0]; exact e⟩
  generalize s • X2 = Z at *
  rcases hs with hs | hs
  · left
    rw [hs] at Z2
    refine frame h (g ℝ) 1 0 (by norm_num) X1 Z (X1 * X1) hX1 hZ hK hX1s (by simp) Z2
      (by simp [Z12]) (by simp [Z21]) (Kr _ hX1) (Kr _ hZ) (Kl _ hX1) (Kl _ hZ) (Kl _ hK) spanZ ?_
    intro N
    simp only [one_mul, zero_mul, add_zero, zero_add]
    rfl
  · right
    rw [hs] at Z2
    have hY1 := h.add_mem hX1 hZ
    have hY2 := h.sub_mem hX1 hZ
    have hK2 : (2:ℝ) • (X1 * X1) ∈ h := h.smul_mem _ hK
    refine frame h (g₁ ℝ) 0 1 (by norm_num) (X1 + Z) (X1 - Z) ((2:ℝ) • (X1 * X1)) hY1 hY2 hK2
      (smul_ne_zero two_ne_zero hX1s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Z2, Z12, Z21]; module
    · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Z2, Z12, Z21]; module
    · rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Z2, Z12, Z21]; module
    · rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Z2, Z12, Z21]; module
    · rw [Matrix.mul_smul, Kr _ hY1, smul_zero]
    · rw [Matrix.mul_smul, Kr _ hY2, smul_zero]
    · rw [Matrix.smul_mul, Kl _ hY1, smul_zero]
    · rw [Matrix.smul_mul, Kl _ hY2, smul_zero]
    · rw [Matrix.smul_mul, Kl _ hK2, smul_zero]
    · intro M hM
      obtain ⟨a, b, c, e⟩ := spanZ M hM
      refine ⟨(a + b) / 2, (a - b) / 2, c / 2, ?_⟩
      rw [e]; module
    · intro N
      simp only [one_mul, zero_mul, add_zero, zero_add]
      constructor
      · rintro ⟨a, b, c, rfl⟩; exact ⟨b, a, c, rfl⟩
      · rintro ⟨a, b, c, rfl⟩; exact ⟨b, a, c, rfl⟩

lemma count : Nat.card (Quot fun h k : {h : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) // IsRealForm h} =>
      Conj h.1 k.1) = 2 := by
  have eqv : Equivalence (fun h k : {h : Submodule ℝ (Matrix (Fin 4) (Fin 4) ℝ) // IsRealForm h} =>
      Conj h.1 k.1) := ⟨fun _ => conj_refl _, conj_symm, conj_trans⟩
  rw [Nat.card_eq_two_iff]
  refine ⟨Quot.mk _ ⟨g ℝ, form_g⟩, Quot.mk _ ⟨g₁ ℝ, form_g₁⟩, ?_, ?_⟩
  · intro h
    exact not_conj ((eqv.quot_mk_eq_iff _ _).1 h)
  · rw [Set.eq_univ_iff_forall]
    rintro ⟨h, hh⟩
    rcases classify h hh with c | c
    · left; exact Quot.sound c
    · right; exact Quot.sound c

end OMA.P_mo_499840_c2

theorem OMA.solution : type_of% @OMA.S_mo_499840_c2.main :=
  ⟨OMA.P_mo_499840_c2.classify, OMA.P_mo_499840_c2.form_g, OMA.P_mo_499840_c2.form_g₁,
    OMA.P_mo_499840_c2.not_conj, OMA.P_mo_499840_c2.count⟩
