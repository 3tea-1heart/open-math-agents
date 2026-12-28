import OMAStatements.S_mo_291645_c2

namespace OMA.P_mo_291645_c2

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix OMA.S_mo_291645_c2

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma tr_nonneg {M : Matrix n n ℂ} (h : M.PosSemidef) : 0 ≤ M.trace.re :=
  (Complex.le_def.1 h.trace_nonneg).1

lemma tr_proj {P M : Matrix n n ℂ} (hP : P * P = P) (hP' : Pᴴ = P) (h : M.PosSemidef) :
    0 ≤ (P * M).trace.re := by
  have h1 := tr_nonneg (h.conjTranspose_mul_mul_same P)
  rwa [hP', Matrix.trace_mul_comm, ← mul_assoc, hP] at h1

/-- The positive spectral projection computes the trace norm. -/
lemma exists_proj (D : Matrix n n ℂ) (hD : D.IsHermitian) :
    ∃ P : Matrix n n ℂ, P * P = P ∧ Pᴴ = P ∧
      traceNorm D = 2 * (P * D).trace.re - D.trace.re := by
  have hs : IsSelfAdjoint D := hD
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ D) := fun f =>
    D.finite_real_spectrum.continuousOn f
  let p : ℝ → ℝ := fun x => if 0 < x then 1 else 0
  refine ⟨cfc p D, ?_, ?_, ?_⟩
  · rw [← cfc_mul p p D (hc _) (hc _)]
    congr 1
    funext x
    simp only [p]
    split_ifs <;> simp
  · exact (cfc_predicate p D : IsSelfAdjoint _)
  · have h1 : CFC.abs D = cfc p D * D + cfc p D * D - D := by
      have h2 : cfc p D * D = cfc (fun x => p x * x) D := by
        conv_lhs => rw [← cfc_id ℝ D hs]
        rw [cfc_id ℝ D hs]
        have := cfc_mul p id D (hc _) (hc _)
        rw [cfc_id ℝ D hs] at this
        exact this.symm
      have h3 : CFC.abs D = cfc (fun x : ℝ => ‖x‖) D := CFC.abs_eq_cfc_norm D hs
      rw [h2, h3, ← cfc_add D _ _ (hc _) (hc _)]
      conv_rhs => rw [← cfc_id ℝ D hs]
      rw [cfc_id ℝ D hs]
      have := cfc_sub (fun x => p x * x + p x * x) id D (hc _) (hc _)
      rw [cfc_id ℝ D hs] at this
      rw [← this]
      congr 1
      funext x
      simp only [p, id, Real.norm_eq_abs]
      split_ifs with h
      · rw [abs_of_pos h]; ring
      · rw [abs_of_nonpos (not_lt.1 h)]; ring
    unfold traceNorm
    rw [h1, trace_sub, trace_add, Complex.sub_re, Complex.add_re]
    ring

lemma ker_of_sum {A B E : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (A + B) * E = 0) : A * E = 0 := by
  have h1 : Eᴴ * A * E + Eᴴ * B * E = 0 := by
    have : Eᴴ * ((A + B) * E) = 0 := by rw [h, mul_zero]
    rw [← this]; noncomm_ring
  have h2 := (hA.conjTranspose_mul_mul_same E).nonneg
  have h3 := (hB.conjTranspose_mul_mul_same E).nonneg
  have h4 : Eᴴ * A * E = 0 := (add_eq_zero_iff_of_nonneg h2 h3).1 h1 |>.1
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hA.nonneg
  rw [star_eq_conjTranspose] at hC
  have h5 : (C * E)ᴴ * (C * E) = 0 := by
    rw [← h4, hC, conjTranspose_mul]; noncomm_ring
  rw [hC, mul_assoc, conjTranspose_mul_self_eq_zero.1 h5, mul_zero]

/-- Facts on the parallel sum `N = A - A G A`. -/
structure Par (A B G N : Matrix n n ℂ) : Prop where
  agb : A * G * B = N
  bga : B * G * A = N
  ags : A * G * (A + B) = A
  bgs : B * G * (A + B) = B
  sga : (A + B) * G * A = A
  sgb : (A + B) * G * B = B
  var : ∀ K : Matrix n n ℂ, (Kᴴ * A * K + (1 - K)ᴴ * B * (1 - K) - N).PosSemidef
  psd : N.PosSemidef

lemma par {A B G : Matrix n n ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hG : (A + B) * G * (A + B) = A + B) : Par A B G (A - A * G * A) := by
  have hAh : Aᴴ = A := hA.isHermitian
  have hBh : Bᴴ = B := hB.isHermitian
  have k1 : (A + B) * (1 - G * (A + B)) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, hG, sub_self]
  have k2 : (A + B) * (1 - Gᴴ * (A + B)) = 0 := by
    have := congrArg conjTranspose hG
    simp only [conjTranspose_mul, conjTranspose_add, hAh, hBh] at this
    rw [mul_sub, mul_one, this, sub_self]
  have ags : A * G * (A + B) = A := by
    have := ker_of_sum hA hB k1
    rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at this
    exact this.symm
  have bgs : B * G * (A + B) = B := by
    have := ker_of_sum hB hA (by rw [add_comm B A]; exact k1)
    rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at this
    exact this.symm
  have ags' : A * Gᴴ * (A + B) = A := by
    have := ker_of_sum hA hB k2
    rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at this
    exact this.symm
  have bgs' : B * Gᴴ * (A + B) = B := by
    have := ker_of_sum hB hA (by rw [add_comm B A]; exact k2)
    rw [mul_sub, mul_one, sub_eq_zero, ← mul_assoc] at this
    exact this.symm
  have sga : (A + B) * G * A = A := by
    have := congrArg conjTranspose ags'
    simpa only [conjTranspose_mul, conjTranspose_add, hAh, hBh, conjTranspose_conjTranspose,
      ← mul_assoc] using this
  have sgb : (A + B) * G * B = B := by
    have := congrArg conjTranspose bgs'
    simpa only [conjTranspose_mul, conjTranspose_add, hAh, hBh, conjTranspose_conjTranspose,
      ← mul_assoc] using this
  have agb : A * G * B = A - A * G * A := by
    rw [mul_add] at ags; rw [eq_sub_iff_add_eq, add_comm]; exact ags
  have bga : B * G * A = A - A * G * A := by
    rw [add_mul, add_mul] at sga; rw [eq_sub_iff_add_eq, add_comm]; exact sga
  have bgb : B * Gᴴ * B = B - (A - A * G * A) := by
    have e1 : B * Gᴴ * B = B * G * B := by
      have e2 : (A + B) * Gᴴ * B = B := by
        have := congrArg conjTranspose bgs
        simpa only [conjTranspose_mul, conjTranspose_add, hAh, hBh, ← mul_assoc] using this
      calc B * Gᴴ * B = (B * G * (A + B)) * Gᴴ * B := by rw [bgs]
        _ = B * G * ((A + B) * Gᴴ * B) := by noncomm_ring
        _ = _ := by rw [e2]
    rw [e1, ← bga, eq_sub_iff_add_eq, ← mul_add, add_comm B A, bgs]
  have key : ∀ K : Matrix n n ℂ, Kᴴ * A * K + (1 - K)ᴴ * B * (1 - K) - (A - A * G * A) =
      (K - G * B)ᴴ * (A + B) * (K - G * B) := by
    intro K
    have e1 : (K - G * B)ᴴ * (A + B) * (K - G * B) =
        Kᴴ * (A + B) * K - Kᴴ * ((A + B) * G * B) - (B * Gᴴ * (A + B)) * K
          + (B * Gᴴ * (A + B)) * G * B := by
      rw [conjTranspose_sub, conjTranspose_mul, hBh]; noncomm_ring
    have e3 : B * G * B = B - (A - A * G * A) := by
      rw [← bga, eq_sub_iff_add_eq, ← mul_add, add_comm B A, bgs]
    rw [e1, sgb, bgs', e3, conjTranspose_sub, conjTranspose_one]
    noncomm_ring
  have var : ∀ K : Matrix n n ℂ,
      (Kᴴ * A * K + (1 - K)ᴴ * B * (1 - K) - (A - A * G * A)).PosSemidef := by
    intro K
    rw [key]
    exact (hA.add hB).conjTranspose_mul_mul_same _
  refine ⟨agb, bga, ags, bgs, sga, sgb, var, ?_⟩
  have h0 := key (G * B)
  rw [sub_self, mul_zero, sub_eq_zero] at h0
  rw [← h0]
  exact (hA.conjTranspose_mul_mul_same _).add (hB.conjTranspose_mul_mul_same _)

/-- The overlap `tr (1-P) A + tr P B` is `1 - ‖A - B‖₁ / 2`. -/
lemma exists_overlap {A B : Matrix n n ℂ} (hA : IsDensity A) (hB : IsDensity B) {ε : ℝ}
    (h : 2 - ε ≤ traceNorm (A - B)) :
    ∃ P : Matrix n n ℂ, P * P = P ∧ Pᴴ = P ∧ 1 - (P * A).trace.re + (P * B).trace.re ≤ ε / 2 := by
  obtain ⟨P, h1, h2, h3⟩ := exists_proj (A - B) (hA.1.isHermitian.sub hB.1.isHermitian)
  refine ⟨P, h1, h2, ?_⟩
  rw [h3, trace_sub, hA.2, hB.2, mul_sub, trace_sub, Complex.sub_re] at h
  simp at h
  linarith

lemma re_smul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp

lemma trace_bound {A B G : Matrix n n ℂ} {ε : ℝ} (h2 : ε ≤ 2)
    (hA : IsDensity A) (hB : IsDensity B) (h : 2 - ε ≤ traceNorm (A - B))
    (hG : (A + B) * G * (A + B) = A + B) :
    (A - A * G * A).trace.re ≤ ε / 2 * (1 - ε / 4) := by
  obtain ⟨P, hP, hP', hd⟩ := exists_overlap hA hB h
  have hp := par hA.1 hB.1 hG
  set a := (P * A).trace.re with ha
  set b := (P * B).trace.re with hb
  set d := 1 - a + b with hdd
  have quad : ∀ (M : Matrix n n ℂ) (s t : ℝ), M.trace = 1 →
      (((s : ℂ) • P + (t : ℂ) • (1 - P))ᴴ * M * ((s : ℂ) • P + (t : ℂ) • (1 - P))).trace.re
        = s ^ 2 * (P * M).trace.re + t ^ 2 * (1 - (P * M).trace.re) := by
    intro M s t hM
    have e1 : ((s : ℂ) • P + (t : ℂ) • (1 - P)) * ((s : ℂ) • P + (t : ℂ) • (1 - P))ᴴ
        = ((s ^ 2 - t ^ 2 : ℝ) : ℂ) • P + ((t ^ 2 : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, hP',
        Complex.star_def, Complex.conj_ofReal, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        mul_sub, sub_mul, mul_one, one_mul, hP, sub_self, smul_zero]
      push_cast
      module
    rw [mul_assoc, trace_mul_comm, mul_assoc, e1, mul_add, trace_add, mul_smul_comm, mul_smul_comm,
      trace_smul, trace_smul, mul_one, hM, trace_mul_comm M P, Complex.add_re, smul_eq_mul,
      smul_eq_mul, re_smul, re_smul]
    simp
    ring
  have h1 := tr_nonneg (hp.var (((d / 2 : ℝ) : ℂ) • P + ((1 - d / 2 : ℝ) : ℂ) • (1 - P)))
  have e2 : (1 : Matrix n n ℂ) - (((d / 2 : ℝ) : ℂ) • P + ((1 - d / 2 : ℝ) : ℂ) • (1 - P))
      = ((1 - d / 2 : ℝ) : ℂ) • P + ((d / 2 : ℝ) : ℂ) • (1 - P) := by
    push_cast
    module
  rw [e2, trace_sub, trace_add, Complex.sub_re, Complex.add_re, quad A _ _ hA.2, quad B _ _ hB.2,
    ← ha, ← hb] at h1
  have h3 : (A - A * G * A).trace.re ≤ d * (1 - d / 2) := by
    have : (d / 2) ^ 2 * a + (1 - d / 2) ^ 2 * (1 - a) +
      ((1 - d / 2) ^ 2 * b + (d / 2) ^ 2 * (1 - b)) = d * (1 - d / 2) := by
      rw [hdd]; ring
    linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hd) (sub_nonneg.2 h2), sq_nonneg (ε / 2 - d)]


/-- The projection onto an eigenvector for the norm of a positive semidefinite matrix. -/
lemma exists_rankone [Nontrivial n] {N : Matrix n n ℂ} (hN : N.PosSemidef) :
    ∃ X : Matrix n n ℂ, Xᴴ = X ∧ X * X = X ∧ X.trace = 1 ∧ N * X = ((‖N‖ : ℝ) : ℂ) • X ∧
      ∀ M : Matrix n n ℂ, X * M * X = (X * M).trace • X := by
  have h1 : ‖N‖ ∈ spectrum ℝ N := CStarAlgebra.norm_mem_spectrum_of_nonneg hN.nonneg
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff] at h1
  obtain ⟨v, hv, h2⟩ := h1
  have h3 : N *ᵥ v = ((‖N‖ : ℝ) : ℂ) • v := by
    rw [sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec] at h2
    rw [← h2]
    ext k
    simp
  set s : ℂ := star v ⬝ᵥ v with hs
  have hs0 : s ≠ 0 := by
    rw [hs, Ne, dotProduct_star_self_eq_zero]; exact hv
  have hsr : star s = s := by
    exact (Matrix.star_dotProduct v v).symm
  have hmul : ∀ M : Matrix n n ℂ, vecMulVec v (star v) * M * vecMulVec v (star v)
      = (star v ⬝ᵥ (M *ᵥ v)) • vecMulVec v (star v) := by
    intro M
    rw [mul_assoc, mul_vecMulVec, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have htr : (vecMulVec v (star v)).trace = s := by
    rw [trace_vecMulVec, hs, dotProduct_comm]
  have hgen : ∀ M : Matrix n n ℂ, (s⁻¹ • vecMulVec v (star v)) * M * (s⁻¹ • vecMulVec v (star v))
      = ((s⁻¹ • vecMulVec v (star v)) * M).trace • (s⁻¹ • vecMulVec v (star v)) := by
    intro M
    have e : (vecMulVec v (star v) * M).trace = star v ⬝ᵥ (M *ᵥ v) := by
      rw [trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
    simp only [smul_mul_assoc, mul_smul_comm, hmul, trace_smul, e, smul_eq_mul, smul_smul]
    congr 1
    ring
  have ht1 : (s⁻¹ • vecMulVec v (star v)).trace = 1 := by
    rw [trace_smul, htr, smul_eq_mul, inv_mul_cancel₀ hs0]
  refine ⟨s⁻¹ • vecMulVec v (star v), ?_, ?_, ht1, ?_, hgen⟩
  · rw [conjTranspose_smul, star_inv₀, hsr, conjTranspose_vecMulVec, star_star]
  · have := hgen 1
    rwa [mul_one, ht1, one_smul] at this
  · rw [mul_smul_comm, mul_vecMulVec, h3, smul_vecMulVec, smul_comm]

lemma step {A U X : Matrix n n ℂ} {l m : ℝ} (hA : A.PosSemidef) (hX : Xᴴ = X)
    (h1 : A * U = (l : ℂ) • X) (h2 : X * U = (m : ℂ) • X) (k : ℝ) :
    (A - ((2 * k * l - k ^ 2 * l * m : ℝ) : ℂ) • X).PosSemidef := by
  have h3 : Uᴴ * A = (l : ℂ) • X := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hA.isHermitian.eq, conjTranspose_smul, hX, Complex.star_def,
      Complex.conj_ofReal] at this
  have h4 := hA.conjTranspose_mul_mul_same (1 - (k : ℂ) • U)
  have e : (1 - (k : ℂ) • U)ᴴ * A * (1 - (k : ℂ) • U)
      = A - ((2 * k * l - k ^ 2 * l * m : ℝ) : ℂ) • X := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, sub_mul, one_mul, smul_mul_assoc, h3, mul_sub, mul_one, sub_mul,
      mul_smul_comm, h1, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, h2]
    push_cast
    module
  rwa [e] at h4

lemma real_of {A U X : Matrix n n ℂ} {l : ℝ} {m : ℂ} (hl : l ≠ 0) (hA : A.PosSemidef)
    (hX : Xᴴ = X) (hXt : X.trace = 1)
    (h1 : A * U = (l : ℂ) • X) (h2 : X * U = m • X) : m = (m.re : ℂ) := by
  have h3 : Uᴴ * A = (l : ℂ) • X := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hA.isHermitian.eq, conjTranspose_smul, hX, Complex.star_def,
      Complex.conj_ofReal] at this
  have h4 : Uᴴ * X = star m • X := by
    have := congrArg conjTranspose h2
    rwa [conjTranspose_mul, conjTranspose_smul, hX] at this
  have h5 : Uᴴ * (A * U) = Uᴴ * A * U := by rw [mul_assoc]
  rw [h1, h3, mul_smul_comm, smul_mul_assoc, h4, h2] at h5
  have h6 := congrArg trace h5
  simp only [trace_smul, hXt, smul_eq_mul, mul_one] at h6
  have h7 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hl) h6
  exact (Complex.conj_eq_iff_re.1 h7).symm

lemma norm_bound [Nontrivial n] {A B G : Matrix n n ℂ} {ε : ℝ} (h0 : 0 ≤ ε)
    (hA : IsDensity A) (hB : IsDensity B) (h : 2 - ε ≤ traceNorm (A - B))
    (hG : (A + B) * G * (A + B) = A + B) :
    ‖A - A * G * A‖ ≤ ε / (2 + ε) := by
  obtain ⟨P, hP, hP', hd⟩ := exists_overlap hA hB h
  have hp := par hA.1 hB.1 hG
  set N := A - A * G * A with hN
  obtain ⟨X, hX, hXX, hXt, hNX, hXM⟩ := exists_rankone hp.psd
  set l : ℝ := ‖N‖ with hl
  rcases (norm_nonneg N).eq_or_lt with hl0 | hl0
  · rw [hl, ← hl0]; positivity
  rw [← hl] at hl0
  have hlc : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl0.ne'
  have a1 : A * (G * B * X) = (l : ℂ) • X := by
    rw [← hNX, ← hp.agb]; noncomm_ring
  have b1 : B * (G * A * X) = (l : ℂ) • X := by
    rw [← hNX, ← hp.bga]; noncomm_ring
  have a2 : X * (G * B * X) = (X * (G * B)).trace • X := by rw [← hXM]; noncomm_ring
  have b2 : X * (G * A * X) = (X * (G * A)).trace • X := by rw [← hXM]; noncomm_ring
  have hXN : X * N = (l : ℂ) • X := by
    have := congrArg conjTranspose hNX
    rwa [conjTranspose_mul, hp.psd.isHermitian.eq, conjTranspose_smul, hX, Complex.star_def,
      Complex.conj_ofReal] at this
  have hs : X * (G * B * X) + X * (G * A * X) = X := by
    have e1 : N * G * (A + B) = N := by
      rw [← hp.bga]
      calc B * G * A * G * (A + B) = B * G * (A * G * (A + B)) := by noncomm_ring
        _ = _ := by rw [hp.ags]
    have e2 : (l : ℂ) • (X * (G * B * X) + X * (G * A * X)) = (l : ℂ) • X := by
      calc (l : ℂ) • (X * (G * B * X) + X * (G * A * X))
          = ((l : ℂ) • X) * (G * (A + B)) * X := by
            rw [← mul_add, ← smul_mul_assoc]; noncomm_ring
        _ = X * (N * G * (A + B)) * X := by rw [← hXN]; noncomm_ring
        _ = (l : ℂ) • X := by rw [e1, hXN, smul_mul_assoc, hXX]
    exact smul_right_injective _ hlc e2
  have a3 := real_of hl0.ne' hA.1 hX hXt a1 a2
  have b3 := real_of hl0.ne' hB.1 hX hXt b1 b2
  set m := (X * (G * B)).trace.re
  set q := (X * (G * A)).trace.re
  rw [a3] at a2
  rw [b3] at b2
  have hmq : m + q = 1 := by
    rw [a2, b2] at hs
    have := congrArg (fun M => (trace M).re) hs
    simpa [hXt] using this
  have sA := step hA.1 hX a1 a2
  have sB := step hB.1 hX b1 b2
  have tA : ∀ k : ℝ, 2 * k * l - k ^ 2 * l * m ≤ 1 := by
    intro k
    have := tr_nonneg (sA k)
    rw [trace_sub, trace_smul, hXt, hA.2, Complex.sub_re, smul_eq_mul, re_smul] at this
    simp only [Complex.one_re] at this
    linarith
  have tB : ∀ k : ℝ, 2 * k * l - k ^ 2 * l * q ≤ 1 := by
    intro k
    have := tr_nonneg (sB k)
    rw [trace_sub, trace_smul, hXt, hB.2, Complex.sub_re, smul_eq_mul, re_smul] at this
    simp only [Complex.one_re] at this
    linarith
  have hm : l ≤ m := by
    have := tA l⁻¹
    have e : 2 * l⁻¹ * l - l⁻¹ ^ 2 * l * m = 2 - m / l := by field_simp
    rw [e] at this
    have h5 : 1 ≤ m / l := by linarith
    rwa [le_div_iff₀ hl0, one_mul] at h5
  have hq : l ≤ q := by
    have := tB l⁻¹
    have e : 2 * l⁻¹ * l - l⁻¹ ^ 2 * l * q = 2 - q / l := by field_simp
    rw [e] at this
    have h5 : 1 ≤ q / l := by linarith
    rwa [le_div_iff₀ hl0, one_mul] at h5
  have h1l : 0 < 1 - l := by linarith
  have low : ∀ r : ℝ, r ≤ 1 - l → l / (1 - l) ≤
      2 * (1 - l)⁻¹ * l - (1 - l)⁻¹ ^ 2 * l * r := by
    intro r hr
    have e : 2 * (1 - l)⁻¹ * l - (1 - l)⁻¹ ^ 2 * l * r - l / (1 - l)
        = l * (1 - l - r) / (1 - l) ^ 2 := by field_simp; ring
    have : 0 ≤ l * (1 - l - r) / (1 - l) ^ 2 := by
      apply div_nonneg (mul_nonneg hl0.le (by linarith)) (by positivity)
    linarith
  have lA := low m (by linarith)
  have lB := low q (by linarith)
  have hXp : X.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self X
    rwa [hX, hXX] at this
  have hQ : (1 - P) * (1 - P) = 1 - P := by
    rw [mul_sub, sub_mul, sub_mul, hP]; simp
  have hQ' : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hP']
  have x1 := tr_proj hP hP' hXp
  have x2 := tr_proj hQ hQ' hXp
  have y1 := tr_proj hP hP' (sB (1 - l)⁻¹)
  have y2 := tr_proj hQ hQ' (sA (1 - l)⁻¹)
  rw [mul_sub, mul_smul_comm, trace_sub, trace_smul, Complex.sub_re, smul_eq_mul, re_smul] at y1 y2
  have z1 : ((1 - P) * X).trace.re = 1 - (P * X).trace.re := by
    rw [sub_mul, one_mul, trace_sub, hXt]; simp
  have z2 : ((1 - P) * A).trace.re = 1 - (P * A).trace.re := by
    rw [sub_mul, one_mul, trace_sub, hA.2]; simp
  have w1 := mul_le_mul_of_nonneg_right lB x1
  have w2 := mul_le_mul_of_nonneg_right lA x2
  rw [z1] at w2 y2
  rw [z2] at y2
  have fin : l / (1 - l) ≤ ε / 2 := by nlinarith
  rw [div_le_div_iff₀ h1l two_pos] at fin
  rw [le_div_iff₀ (by linarith)]
  linarith

/-! The extremal examples are diagonal, with two nonzero entries. -/

/-- The diagonal matrix with entries `x` at `i`, `y` at `j` and zero elsewhere. -/
noncomputable def dg (i j : n) (x y : ℝ) : Matrix n n ℂ :=
  diagonal fun k => if k = i then (x : ℂ) else if k = j then (y : ℂ) else 0

lemma dg_mul (i j : n) (x y x' y' : ℝ) :
    dg i j x y * dg i j x' y' = dg i j (x * x') (y * y') := by
  unfold dg
  rw [diagonal_mul_diagonal]
  congr 1; funext k; split_ifs <;> simp

lemma dg_add (i j : n) (x y x' y' : ℝ) :
    dg i j x y + dg i j x' y' = dg i j (x + x') (y + y') := by
  unfold dg
  rw [diagonal_add]
  congr 1; funext k; split_ifs <;> simp

lemma dg_sub (i j : n) (x y x' y' : ℝ) :
    dg i j x y - dg i j x' y' = dg i j (x - x') (y - y') := by
  unfold dg
  rw [diagonal_sub]
  congr 1; funext k; split_ifs <;> simp

lemma dg_herm (i j : n) (x y : ℝ) : (dg i j x y)ᴴ = dg i j x y := by
  unfold dg
  rw [diagonal_conjTranspose]
  congr 1; funext k; simp only [Pi.star_apply]; split_ifs <;> simp

lemma dg_psd (i j : n) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : (dg i j x y).PosSemidef := by
  unfold dg
  refine PosSemidef.diagonal fun k => ?_
  simp only [Pi.zero_apply]
  split_ifs
  · exact Complex.zero_le_real.2 hx
  · exact Complex.zero_le_real.2 hy
  · exact le_rfl

lemma dg_trace {i j : n} (hij : i ≠ j) (x y : ℝ) : (dg i j x y).trace = ((x + y : ℝ) : ℂ) := by
  unfold dg
  rw [trace_diagonal]
  have : ∀ k : n, (if k = i then (x : ℂ) else if k = j then (y : ℂ) else 0)
      = (if k = i then (x : ℂ) else 0) + (if k = j then (y : ℂ) else 0) := by
    intro k
    by_cases h1 : k = i
    · simp [h1, hij]
    · simp [h1]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  push_cast; rfl

lemma dg_traceNorm {i j : n} (hij : i ≠ j) (x y : ℝ) : traceNorm (dg i j x y) = |x| + |y| := by
  have : CFC.abs (dg i j x y) = dg i j |x| |y| := by
    refine CFC.sqrt_unique ?_ (dg_psd i j (abs_nonneg x) (abs_nonneg y)).nonneg
    rw [star_eq_conjTranspose, dg_herm, dg_mul, dg_mul, abs_mul_abs_self, abs_mul_abs_self]
  rw [traceNorm, this, dg_trace hij, Complex.ofReal_re]

lemma dg_norm (i j : n) {x y : ℝ} (h : |y| ≤ |x|) : ‖dg i j x y‖ = |x| := by
  unfold dg
  rw [l2_opNorm_diagonal]
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (abs_nonneg x)).2 fun k => ?_
    split_ifs
    · simp
    · simpa using h
    · simp
  · have := norm_le_pi_norm
      (fun k => if k = i then (x : ℂ) else if k = j then (y : ℂ) else 0) i
    simpa using this

lemma dg_pinv (i j : n) (x y : ℝ) : IsPseudoinverse (dg i j x y) (dg i j x⁻¹ y⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dg_mul, dg_mul, mul_inv_mul_cancel, mul_inv_mul_cancel]
  · rw [dg_mul, dg_mul]
    congr 1
    · simpa using mul_inv_mul_cancel x⁻¹
    · simpa using mul_inv_mul_cancel y⁻¹
  · rw [dg_mul]; exact dg_herm _ _ _ _
  · rw [dg_mul]; exact dg_herm _ _ _ _

lemma dg_density {i j : n} (hij : i ≠ j) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y = 1) :
    IsDensity (dg i j x y) :=
  ⟨dg_psd i j hx hy, by rw [dg_trace hij, h, Complex.ofReal_one]⟩

end OMA.P_mo_291645_c2

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator in
open OMA.S_mo_291645_c2 OMA.P_mo_291645_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_291645_c2.main := by
  intro n _ _ _ ε h0 h2
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · refine ⟨dg i j (1 - ε / 4) (ε / 4), dg i j (ε / 4) (1 - ε / 4), _,
      dg_density hij (by linarith) (by linarith) (by ring),
      dg_density hij (by linarith) (by linarith) (by ring), ?_,
      by rw [dg_add]; exact dg_pinv i j _ _, ?_⟩
    · rw [dg_sub, dg_traceNorm hij, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have e1 : 1 - ε / 4 + ε / 4 = 1 := by ring
      have e2 : ε / 4 + (1 - ε / 4) = 1 := by ring
      rw [e1, e2, inv_one, dg_mul, dg_mul, dg_sub, dg_traceNorm hij, abs_of_nonpos (by nlinarith),
        abs_of_nonpos (by nlinarith)]
      ring
  · rintro r ⟨A, B, G, hA, hB, h, hG, rfl⟩
    have hp := (par hA.1 hB.1 hG.mul_mul_left).psd
    have : traceNorm (A * G * A - A) = (A - A * G * A).trace.re := by
      rw [traceNorm, ← neg_sub, CFC.abs_neg, CFC.abs_of_nonneg _ hp.nonneg]
    rw [this]
    exact trace_bound h2 hA hB h hG.mul_mul_left
  · refine ⟨dg i j (ε / 2) (1 - ε / 2), dg i j 1 0, _,
      dg_density hij (by linarith) (by linarith) (by ring),
      dg_density hij (by linarith) (by linarith) (by ring), ?_,
      by rw [dg_add]; exact dg_pinv i j _ _, ?_⟩
    · rw [dg_sub, dg_traceNorm hij, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
      linarith
    · have e1 : ε / 2 * (ε / 2 + 1)⁻¹ * (ε / 2) - ε / 2 = - (ε / (2 + ε)) := by
        have : ε / 2 + 1 ≠ 0 := by positivity
        have : 2 + ε ≠ 0 := by positivity
        field_simp
        ring
      have e2 : (1 - ε / 2) * (1 - ε / 2 + 0)⁻¹ * (1 - ε / 2) - (1 - ε / 2) = 0 := by
        rw [add_zero, mul_inv_mul_cancel, sub_self]
      show _ = ‖_‖
      rw [dg_mul, dg_mul, dg_sub, e1, e2, dg_norm i j (by simp), abs_neg, abs_of_nonneg]
      positivity
  · rintro r ⟨A, B, G, hA, hB, h, hG, rfl⟩
    show ‖_‖ ≤ _
    rw [← norm_neg, neg_sub]
    exact norm_bound h0 hA hB h hG.mul_mul_left
