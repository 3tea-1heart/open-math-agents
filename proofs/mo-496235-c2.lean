import OMAStatements.S_mo_496235_c2

namespace OMA.P_mo_496235_c2

open OMA.S_mo_496235_c2
open scoped Matrix.Norms.Operator

/-- The dyad `u ⊗ v`. -/
def dy (u v : Fin 3 → ℝ) : Tensor2 := Matrix.of fun p q => u p * v q

lemma dy_mul (u v w z : Fin 3 → ℝ) : dy u v * dy w z = (∑ p, v p * w p) • dy u z := by
  ext i j
  simp only [dy, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma spectral_eq (N : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    spectral N c = ∑ k, c k • dy (N k) (N k) := by
  ext i j
  simp [spectral, dy, Matrix.sum_apply]

lemma spectral_conj (N : Fin 3 → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    spectral N c = (Matrix.of N).transpose * Matrix.diagonal c * Matrix.of N := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [spectral, Matrix.of_apply, Matrix.mul_diagonal, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma spectral_mul_dy {N : Fin 3 → Fin 3 → ℝ} (hN : ∀ a b, ∑ p, N a p * N b p = δ a b)
    (c : Fin 3 → ℝ) (a b : Fin 3) : spectral N c * dy (N a) (N b) = c a • dy (N a) (N b) := by
  rw [spectral_eq, Finset.sum_mul, Finset.sum_eq_single a]
  · simp [dy_mul, hN, δ]
  · intro k _ hk
    simp [dy_mul, hN, δ, hk]
  · simp

lemma dy_mul_spectral {N : Fin 3 → Fin 3 → ℝ} (hN : ∀ a b, ∑ p, N a p * N b p = δ a b)
    (c : Fin 3 → ℝ) (a b : Fin 3) : dy (N a) (N b) * spectral N c = c b • dy (N a) (N b) := by
  rw [spectral_eq, Finset.mul_sum, Finset.sum_eq_single b]
  · simp [dy_mul, hN, δ]
  · intro k _ hk
    simp [dy_mul, hN, δ, hk.symm]
  · simp

lemma of_mul_transpose {N : Fin 3 → Fin 3 → ℝ} (hN : ∀ a b, ∑ p, N a p * N b p = δ a b) :
    Matrix.of N * (Matrix.of N).transpose = 1 := by
  ext a b
  simp [Matrix.mul_apply, hN, δ, Matrix.one_apply]

lemma exp_spectral {N : Fin 3 → Fin 3 → ℝ} (hN : ∀ a b, ∑ p, N a p * N b p = δ a b)
    {lam : Fin 3 → ℝ} (hl : ∀ k, 0 < lam k) :
    cauchyGreen (spectral N fun k => Real.log (lam k)) = spectral N fun k => lam k ^ 2 := by
  have h1 := of_mul_transpose hN
  have h2 : (Matrix.of N).transpose * Matrix.of N = 1 := mul_eq_one_comm.mp h1
  let U : Tensor2ˣ := ⟨(Matrix.of N).transpose, Matrix.of N, h2, h1⟩
  have h3 : (2 : ℝ) • spectral N (fun k => Real.log (lam k))
      = (U : Tensor2) * Matrix.diagonal (fun k => 2 * Real.log (lam k)) * ((U⁻¹ : Tensor2ˣ) : Tensor2) := by
    change _ = (Matrix.of N).transpose * _ * Matrix.of N
    rw [← spectral_conj]
    ext i j
    simp [spectral, Finset.mul_sum, mul_assoc]
  have h4 : NormedSpace.exp (fun k => 2 * Real.log (lam k)) = fun k => lam k ^ 2 := by
    ext k
    rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]
    beta_reduce
    rw [two_mul, Real.exp_add, Real.exp_log (hl k)]
    ring
  rw [cauchyGreen, h3, Matrix.exp_units_conj, Matrix.exp_diagonal, h4, spectral_conj]
  rfl

lemma cg_diff (H : Tensor2) : DifferentiableAt ℝ cauchyGreen H := by
  have h := (NormedSpace.exp_analytic (𝕂 := ℝ) ((2 : ℝ) • H)).differentiableAt
  exact h.comp H (differentiableAt_id.const_smul (2 : ℝ))

/-- Eigendyads with different eigenvalues. -/
lemma line_ne {H E C : Tensor2} {x y u v : ℝ} (h1 : H * E = x • E) (h2 : E * H = y • E)
    (h3 : E * E = 0) (hxy : x ≠ y) (hC : cauchyGreen H = C) (h4 : C * E = u • E)
    (h5 : E * C = v • E) (t : ℝ) :
    cauchyGreen (H + t • E) = C + t • ((u - v) / (x - y)) • E := by
  have hd : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hd' : x - y ≠ 0 := sub_ne_zero.mpr hxy
  let s := t / (y - x)
  have key : ∀ (M : Tensor2) (x y : ℝ), M * E = x • E → E * M = y • E →
      (1 + s • E) * M * (1 - s • E) = M + (s * (y - x)) • E := by
    intro M x y h1 h2
    have h6 : E * M * E = 0 := by rw [h2, smul_mul_assoc, h3, smul_zero]
    simp only [add_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h6,
      smul_zero]
    module
  let U : Tensor2ˣ := ⟨1 + s • E, 1 - s • E,
    by simp [add_mul, mul_sub, h3], by simp [sub_mul, mul_add, h3]⟩
  have h7 : (2 : ℝ) • (H + t • E) = (U : Tensor2) * ((2 : ℝ) • H) * ((U⁻¹ : Tensor2ˣ) : Tensor2) := by
    change _ = (1 + s • E) * ((2 : ℝ) • H) * (1 - s • E)
    rw [mul_smul_comm, smul_mul_assoc, key H x y h1 h2, div_mul_cancel₀ _ hd]
  rw [cauchyGreen] at hC ⊢
  rw [h7, Matrix.exp_units_conj, hC]
  change (1 + s • E) * C * (1 - s • E) = _
  rw [key C u v h4 h5, smul_smul]
  congr 2
  simp only [s]
  field_simp
  ring

/-- Eigendyads with equal eigenvalues. -/
lemma line_eq {H E C : Tensor2} {x u : ℝ} (h1 : H * E = x • E) (h2 : E * H = x • E)
    (hC : cauchyGreen H = C) (h4 : C * E = u • E) :
    HasDerivAt (fun t : ℝ => cauchyGreen (H + t • E)) ((2 * u) • E) 0 := by
  have hc : Commute H E := by rw [Commute, SemiconjBy, h1, h2]
  have h5 : (fun t : ℝ => cauchyGreen (H + t • E))
      = fun t : ℝ => C * NormedSpace.exp (t • ((2 : ℝ) • E)) := by
    ext1 t
    have : (2 : ℝ) • (H + t • E) = (2 : ℝ) • H + t • ((2 : ℝ) • E) := by module
    rw [cauchyGreen, this, Matrix.exp_add_of_commute, ← hC, cauchyGreen]
    exact ((hc.smul_right _).smul_right _).smul_left _
  rw [h5]
  have h6 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) ((2 : ℝ) • E) (0 : ℝ)).const_mul C
  have h7 : C * (NormedSpace.exp ((0 : ℝ) • ((2 : ℝ) • E)) * ((2 : ℝ) • E)) = (2 * u) • E := by
    rw [zero_smul, NormedSpace.exp_zero, one_mul, mul_smul_comm, h4, smul_smul]
  exact h7 ▸ h6

lemma log_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) : Real.log x ≠ Real.log y :=
  fun e => h (Real.log_injOn_pos hx hy e)

lemma fderiv_dy {N : Fin 3 → Fin 3 → ℝ} (hN : ∀ a b, ∑ p, N a p * N b p = δ a b)
    {lam : Fin 3 → ℝ} (hl : ∀ k, 0 < lam k) (a b : Fin 3) :
    fderiv ℝ cauchyGreen (spectral N fun k => Real.log (lam k)) (dy (N a) (N b))
      = θ lam a b • dy (N a) (N b) := by
  set H := spectral N fun k => Real.log (lam k) with hH
  set E := dy (N a) (N b) with hE
  have hd : HasDerivAt (fun t : ℝ => cauchyGreen (H + t • E)) (fderiv ℝ cauchyGreen H E) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => H + t • E) E 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const E).const_add H
      rw [one_smul] at h
      exact h
    have h2 : HasFDerivAt cauchyGreen (fderiv ℝ cauchyGreen H) (H + (0 : ℝ) • E) := by
      rw [zero_smul, add_zero]
      exact (cg_diff H).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => H + t • E) (0 : ℝ) h2 h1
  refine hd.unique ?_
  have e1 := spectral_mul_dy hN (fun k => Real.log (lam k)) a b
  have e2 := dy_mul_spectral hN (fun k => Real.log (lam k)) a b
  have e3 := spectral_mul_dy hN (fun k => lam k ^ 2) a b
  have e4 := dy_mul_spectral hN (fun k => lam k ^ 2) a b
  by_cases hab : lam a = lam b
  · rw [θ, if_pos hab]
    refine line_eq e1 ?_ (exp_spectral hN hl) e3
    rw [hab]; exact e2
  · rw [θ, if_neg hab]
    have hne : a ≠ b := fun h => hab (by rw [h])
    have e5 : E * E = 0 := by simp [hE, dy_mul, hN, δ, hne.symm]
    have := line_ne e1 e2 e5 (log_ne (hl a) (hl b) hab) (exp_spectral hN hl) e3 e4
    rw [funext this]
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const
      (((lam a ^ 2 - lam b ^ 2) / (Real.log (lam a) - Real.log (lam b))) • E)).const_add
        (spectral N fun k => lam k ^ 2)
    rw [one_smul] at h
    exact h

lemma dy_mul_mul (u v w z : Fin 3 → ℝ) (X : Tensor2) :
    dy u v * X * dy w z = (∑ k, ∑ l, v k * w l * X k l) • dy u z := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.smul_apply, dy, Matrix.of_apply, smul_eq_mul,
    Fin.sum_univ_three]
  ring

lemma expand {N : Fin 3 → Fin 3 → ℝ} (hN : ∀ a b, ∑ p, N a p * N b p = δ a b) (X : Tensor2) :
    X = ∑ a, ∑ b, (∑ k, ∑ l, N a k * N b l * X k l) • dy (N a) (N b) := by
  have h1 : ∑ a, dy (N a) (N a) = 1 := by
    rw [← mul_eq_one_comm.mp (of_mul_transpose hN)]
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, dy]
  calc X = (∑ a, dy (N a) (N a)) * X * (∑ b, dy (N b) (N b)) := by
        rw [h1, Matrix.one_mul, Matrix.mul_one]
    _ = _ := by simp only [Finset.sum_mul, Finset.mul_sum, dy_mul_mul]; exact Finset.sum_comm

lemma fderiv_formula {N : Fin 3 → Fin 3 → ℝ} (hN : ∀ a b, ∑ p, N a p * N b p = δ a b)
    {lam : Fin 3 → ℝ} (hl : ∀ k, 0 < lam k) (X : Tensor2) (p q : Fin 3) :
    fderiv ℝ cauchyGreen (spectral N fun k => Real.log (lam k)) X p q
      = ∑ a, ∑ b, (∑ k, ∑ l, N a k * N b l * X k l) * (θ lam a b * (N a p * N b q)) := by
  conv_lhs => rw [expand hN X]
  simp only [map_sum, map_smul, fderiv_dy hN hl]
  simp [Matrix.sum_apply, dy]

lemma K_not_unit (F : Tensor2) : ¬ IsUnit (K F) := by
  intro h
  have h1 := Matrix.mulVec_injective_of_isUnit h
  let w : Fin 3 × Fin 3 → ℝ := fun pq => δ pq.1 0 * δ pq.2 1 - δ pq.1 1 * δ pq.2 0
  have h2 : (K F).mulVec w = (K F).mulVec 0 := by
    ext ⟨i, m⟩
    simp only [Matrix.mulVec_zero, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, K,
      Matrix.of_apply, w, Fin.sum_univ_three, Pi.zero_apply]
    fin_cases m <;> simp [δ]
  have h3 := congrFun (h1 h2) (0, 1)
  simp [w, δ] at h3

lemma K_mul_L (F : Tensor2) (hF : F.det ≠ 0) : (K F).transpose * L F = symId := by
  have hG : F⁻¹ * F = 1 := Matrix.nonsing_inv_mul F (isUnit_iff_ne_zero.mpr hF)
  have hg : ∀ p s, ∑ i, F⁻¹ p i * F i s = δ p s := by
    intro p s
    rw [← Matrix.mul_apply, hG, Matrix.one_apply, δ]
  ext ⟨r, s⟩ ⟨p, q⟩
  have h1 : ((K F).transpose * L F) (r, s) (p, q)
      = (δ r q * (∑ i, F⁻¹ p i * F i s) + δ r p * (∑ i, F⁻¹ q i * F i s)
        + δ s q * (∑ i, F⁻¹ p i * F i r) + δ s p * (∑ i, F⁻¹ q i * F i r)) / 4 := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, K, L,
      Matrix.of_apply, Fin.sum_univ_three]
    generalize F⁻¹ = G
    fin_cases r <;> fin_cases s <;> fin_cases p <;> fin_cases q <;> simp [δ] <;> ring
  rw [h1]
  simp only [hg, symId, Matrix.of_apply]
  have hs : ∀ a b, δ a b = δ b a := fun a b => by simp [δ, eq_comm]
  rw [hs p s, hs q s, hs p r, hs q r]
  ring

end OMA.P_mo_496235_c2

open OMA.S_mo_496235_c2 OMA.P_mo_496235_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_496235_c2.main := by
  intro F N lam hF hN hl hC
  refine ⟨⟨K_not_unit F, K_mul_L F hF⟩, ?_⟩
  rintro H rfl
  refine ⟨(exp_spectral hN hl).trans hC.symm, cg_diff _, ?_, ?_⟩
  · intro X p q
    rw [fderiv_formula hN hl]
    simp only [dCdH, Matrix.of_apply, Fin.sum_univ_three]
    ring
  · intro X hX p q
    rw [fderiv_formula hN hl]
    have h10 : X 1 0 = X 0 1 := hX.apply 0 1
    have h20 : X 2 0 = X 0 2 := hX.apply 0 2
    have h21 : X 2 1 = X 1 2 := hX.apply 1 2
    simp only [dCdHsym, Matrix.of_apply, Fin.sum_univ_three, h10, h20, h21]
    ring
