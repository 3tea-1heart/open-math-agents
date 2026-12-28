import OMAStatements.S_mo_131984_c2

namespace OMA.P_mo_131984_c2
open OMA.S_mo_131984_c2 Matrix MeasureTheory
open scoped ComplexOrder

variable {N K : ℕ}

lemma inj (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) : Function.Injective A.mulVec := by
  rw [Matrix.mulVec_injective_iff]
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_cols]
  simp [h]

lemma gram_pos (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) (d : Fin N → ℝ)
    (hd : ∀ i, 0 < d i) : (wgram A d).PosDef := by
  unfold wgram
  refine Matrix.PosDef.conjTranspose_mul_mul_same ?_ (inj A h)
  exact Matrix.PosDef.diagonal (fun i => by exact_mod_cast hd i)

lemma S_pos (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) : (Aᴴ * A).PosDef := by
  have := gram_pos A h (fun _ => 1) (fun _ => one_pos)
  simpa [wgram] using this

lemma tr_const (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) (x : ℝ) (hx : x ≠ 0) :
    IsUnit (wgram A (fun _ => x)) ∧ tr A (fun _ => x) = (K : ℂ) * (x : ℂ)⁻¹ := by
  have hS := (S_pos A h).isUnit
  have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx
  have e : wgram A (fun _ => x) = (x : ℂ) • (Aᴴ * A) := by
    unfold wgram
    rw [← Matrix.smul_one_eq_diagonal]
    simp
  have e2 : ((x : ℂ)⁻¹ • (Aᴴ * A)⁻¹) * ((x : ℂ) • (Aᴴ * A)) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hx', one_smul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hS)]
  refine ⟨?_, ?_⟩
  · rw [e]; exact IsUnit.of_mul_eq_one_right _ e2
  · unfold tr
    rw [e, Matrix.inv_eq_left_inv e2, Matrix.smul_mul,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hS)]
    simp [mul_comm]

/-- The uniform law on four scalar matrices. -/
lemma four (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) (b v : ℝ) (x : Fin 4 → ℝ)
    (h0 : ∀ j, x j ≠ 0) (h1 : ∑ j, x j = 4 * b) (h2 : ∑ j, K * (x j)⁻¹ = 4 * v)
    (good : (Fin N → ℝ) → Prop) (hg : ∀ j, good (fun _ => x j)) : v ∈ values A b good := by
  have fin : ∀ j : Fin 4, (4 : ENNReal)⁻¹ ≠ ⊤ := by intro j; simp
  have intg : ∀ {E : Type} [NormedAddCommGroup E] (f : (Fin N → ℝ) → E),
      Integrable f (∑ j : Fin 4, (4 : ENNReal)⁻¹ • Measure.dirac (fun _ : Fin N => x j)) := by
    intro E _ f
    rw [integrable_finsetSum_measure]
    intro j _
    exact (integrable_dirac (by simp)).smul_measure (fin j)
  refine ⟨∑ j : Fin 4, (4 : ENNReal)⁻¹ • Measure.dirac (fun _ => x j), ⟨?_⟩, ?_, ?_, intg _, ?_⟩
  · simp [ENNReal.mul_inv_cancel]
  · intro i
    refine ⟨intg _, ?_⟩
    rw [integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure (fin j))]
    simp only [integral_smul_measure, integral_dirac]
    rw [← Finset.smul_sum, h1]
    simp
  · rw [ae_finsetSum_measure_iff]
    intro j _
    refine Measure.ae_smul_measure ?_ _
    rw [ae_dirac_eq]
    exact hg j
  · rw [integral_finsetSum_measure (fun j _ => (integrable_dirac (by simp)).smul_measure (fin j))]
    simp only [integral_smul_measure, integral_dirac]
    rw [← Finset.smul_sum]
    have : ∑ j, tr A (fun _ => x j) = ((4 * v : ℝ) : ℂ) := by
      rw [← h2]
      push_cast
      exact Finset.sum_congr rfl fun j _ => (tr_const A h _ (h0 j)).2
    rw [this, Complex.real_smul, ← Complex.ofReal_mul]
    simp

lemma pair (b r : ℝ) (hb : 0 < b) (h : r < 0 ∨ 1 / b ≤ r) :
    ∃ x y : ℝ, x ≠ 0 ∧ y ≠ 0 ∧ x + y = 2 * b ∧ x⁻¹ + y⁻¹ = 2 * r ∧ (1 / b ≤ r → 0 < x ∧ 0 < y) := by
  have hr : r ≠ 0 := by
    rcases h with h | h
    · exact h.ne
    · exact (lt_of_lt_of_le (by positivity) h).ne'
  have hs : 0 ≤ b ^ 2 - b / r := by
    rcases h with h | h
    · have := div_neg_of_pos_of_neg hb h
      nlinarith [sq_nonneg b]
    · have hr0 : 0 < r := lt_of_lt_of_le (by positivity) h
      rw [sub_nonneg, div_le_iff₀ hr0]
      rw [div_le_iff₀ hb] at h
      nlinarith
  have hq := Real.sq_sqrt hs
  have hq0 := Real.sqrt_nonneg (b ^ 2 - b / r)
  set s := Real.sqrt (b ^ 2 - b / r)
  have hp : (b + s) * (b - s) = b / r := by linear_combination -hq
  have hne : (b + s) * (b - s) ≠ 0 := by rw [hp]; exact div_ne_zero hb.ne' hr
  have h1 := left_ne_zero_of_mul hne
  have h2 := right_ne_zero_of_mul hne
  refine ⟨b + s, b - s, h1, h2, by ring, ?_, ?_⟩
  · have : (b + s)⁻¹ + (b - s)⁻¹ = 2 * b / ((b + s) * (b - s)) := by field_simp; ring
    rw [this, hp]; field_simp
  · intro h
    have hr0 : 0 < r := lt_of_lt_of_le (by positivity) h
    have h3 : 0 < b + s := by linarith
    exact ⟨h3, (pos_iff_pos_of_mul_pos (by rw [hp]; positivity)).1 h3⟩

lemma attain_pos (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) (hK : 0 < K) (b v : ℝ)
    (hb : 0 < b) (hv : K / b ≤ v) (good : (Fin N → ℝ) → Prop)
    (hg : ∀ x : ℝ, 0 < x → good (fun _ => x)) : v ∈ values A b good := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hr : 1 / b ≤ v / K := by
    rw [le_div_iff₀ hK']; calc 1 / b * K = K / b := by ring
      _ ≤ v := hv
  obtain ⟨x, y, hx, hy, e1, e2, hp⟩ := pair b (v / K) hb (Or.inr hr)
  obtain ⟨px, py⟩ := hp hr
  refine four A h b v ![x, y, x, y] ?_ ?_ ?_ good ?_
  · intro j; fin_cases j <;> simp [hx, hy]
  · simp [Fin.sum_univ_four]; linarith
  · simp only [← Finset.mul_sum]
    simp [Fin.sum_univ_four]
    have : (K : ℝ) * (x⁻¹ + y⁻¹) = 2 * v := by rw [e2]; field_simp
    linarith
  · intro j; fin_cases j
    exacts [hg x px, hg y py, hg x px, hg y py]

lemma attain_all (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) (hK : 0 < K) (b v : ℝ)
    (hb : 0 < b) : v ∈ values A b (fun d => IsUnit (wgram A d)) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hb' : 0 < 1 / b := by positivity
  have key : ∃ r s : ℝ, r + s = 2 * (v / K) ∧ (r < 0 ∨ 1 / b ≤ r) ∧ (s < 0 ∨ 1 / b ≤ s) := by
    refine ⟨-(1 / b) - |2 * (v / K)|, 2 * (v / K) + 1 / b + |2 * (v / K)|, by ring, Or.inl ?_, Or.inr ?_⟩
    · linarith [abs_nonneg (2 * (v / K))]
    · linarith [neg_abs_le (2 * (v / K))]
  obtain ⟨r, s, hrs, hr, hs⟩ := key
  obtain ⟨x, y, hx, hy, e1, e2, -⟩ := pair b r hb hr
  obtain ⟨z, w, hz, hw, e3, e4, -⟩ := pair b s hb hs
  have hne : ∀ j, (![x, y, z, w] : Fin 4 → ℝ) j ≠ 0 := by
    intro j; fin_cases j <;> simp [hx, hy, hz, hw]
  refine four A h b v ![x, y, z, w] hne ?_ ?_ _ (fun j => (tr_const A h _ (hne j)).1)
  · simp [Fin.sum_univ_four]; linarith
  · simp only [← Finset.mul_sum]
    simp only [Fin.sum_univ_four]
    simp
    have e5 : x⁻¹ + y⁻¹ + z⁻¹ + w⁻¹ = 4 * (v / K) := by linarith
    rw [e5]; field_simp

/-- The tangent inequality. -/
lemma tangent (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) (b : ℝ) (hb : 0 < b)
    (d : Fin N → ℝ) (hd : (wgram A d).PosDef) :
    2 * (K / b) - (∑ i, d i * ((A * (Aᴴ * A)⁻¹ * Aᴴ) i i).re) / b ^ 2 ≤ (tr A d).re := by
  have hb' : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hS := S_pos A h
  have hSu := (Matrix.isUnit_iff_isUnit_det _).1 hS.isUnit
  have hMu := (Matrix.isUnit_iff_isUnit_det _).1 hd.isUnit
  set M := wgram A d with hM
  set T := (Aᴴ * A)⁻¹ with hT
  set c : ℂ := (b : ℂ)⁻¹ with hc
  have hcs : star c = c := by simp [hc]
  have hTh : Tᴴ = T := hS.isHermitian.inv
  have hMh : (M⁻¹)ᴴ = M⁻¹ := hd.isHermitian.inv
  have hY : (M⁻¹ - c • T)ᴴ = M⁻¹ - c • T := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hTh, hMh, hcs]
  have p1 : ((M⁻¹ - c • T)ᴴ * M * (M⁻¹ - c • T)).PosSemidef :=
    hd.posSemidef.conjTranspose_mul_mul_same _
  have p2 := (p1.mul_mul_conjTranspose_same A).trace_nonneg
  have e1 : (M⁻¹ - c • T)ᴴ * M * (M⁻¹ - c • T) = M⁻¹ - (2 * c) • T + (c * c) • (T * M * T) := by
    rw [hY]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.nonsing_inv_mul _ hMu, Matrix.one_mul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hMu, Matrix.mul_one, smul_sub, smul_smul]
    rw [two_mul, add_smul]
    abel
  have e2 : trace (A * ((M⁻¹ - c • T)ᴴ * M * (M⁻¹ - c • T)) * Aᴴ)
      = tr A d - 2 * c * K + c * c * trace (T * M) := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace_mul_comm, e1]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul]
    rw [Matrix.mul_assoc (T * M) T, Matrix.nonsing_inv_mul _ hSu]
    simp [tr, hM]
  have e3 : trace (T * M) = ∑ i, (d i : ℂ) * (A * T * Aᴴ) i i := by
    rw [hM]; unfold wgram
    rw [Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc T, Matrix.trace_mul_comm, Matrix.mul_assoc,
      ← Matrix.mul_assoc A]
    simp [Matrix.trace, Matrix.diagonal_mul]
  rw [e2, e3] at p2
  have p3 := (Complex.le_def.1 p2).1
  have hcc : c = ((b⁻¹ : ℝ) : ℂ) := by simp [hc]
  rw [hcc] at p3
  have e4 : (∑ i, (d i : ℂ) * (A * T * Aᴴ) i i).re = ∑ i, d i * ((A * T * Aᴴ) i i).re := by
    simp [Complex.re_sum]
  have e5 : (tr A d - 2 * ((b⁻¹ : ℝ) : ℂ) * K + ((b⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) *
      ∑ i, (d i : ℂ) * (A * T * Aᴴ) i i).re = (tr A d).re - 2 * b⁻¹ * K + b⁻¹ * b⁻¹ *
      ∑ i, d i * ((A * T * Aᴴ) i i).re := by
    rw [← e4, Complex.add_re, Complex.sub_re, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    congr 2
    have : (2 * ((b⁻¹ : ℝ) : ℂ) * K) = ((2 * b⁻¹ * K : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  rw [e5] at p3
  simp only [Complex.zero_re] at p3
  have e6 : (∑ i, d i * ((A * T * Aᴴ) i i).re) / b ^ 2 = b⁻¹ * b⁻¹ *
      ∑ i, d i * ((A * T * Aᴴ) i i).re := by field_simp
  rw [e6, div_eq_mul_inv]
  linarith

lemma lower (A : Matrix (Fin N) (Fin K) ℂ) (h : A.rank = K) (b v : ℝ) (hb : 0 < b)
    (hv : v ∈ values A b (fun d => (wgram A d).PosDef)) : K / b ≤ v := by
  obtain ⟨P, hP, hm, hg, hi, he⟩ := hv
  have hSu := (Matrix.isUnit_iff_isUnit_det _).1 (S_pos A h).isUnit
  have hsum : ∑ i, ((A * (Aᴴ * A)⁻¹ * Aᴴ) i i).re = K := by
    have : trace (A * (Aᴴ * A)⁻¹ * Aᴴ) = K := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hSu]; simp
    have := congrArg Complex.re this
    simpa [Matrix.trace, Complex.re_sum] using this
  have i1 : Integrable (fun d : Fin N → ℝ => ∑ i, d i * ((A * (Aᴴ * A)⁻¹ * Aᴴ) i i).re) P :=
    integrable_finsetSum _ fun i _ => (hm i).1.mul_const _
  have hmono := integral_mono_ae ((integrable_const (2 * (K / b))).sub (i1.div_const (b ^ 2)))
    hi.re (hg.mono fun d hd => tangent A h b hb d hd)
  have r1 : ∫ d, RCLike.re (tr A d) ∂P = v := by
    rw [integral_re hi, he]; simp
  have r2 : ∫ d, (2 * ((K : ℝ) / b) - (∑ i, d i * ((A * (Aᴴ * A)⁻¹ * Aᴴ) i i).re) / b ^ 2) ∂P
      = K / b := by
    rw [integral_sub (integrable_const _) (i1.div_const _), integral_div,
      integral_finsetSum _ (fun i _ => (hm i).1.mul_const _)]
    simp only [integral_mul_const, (hm _).2, ← Finset.mul_sum, hsum]
    simp
    field_simp
    ring
  rw [← r1, ← r2]
  exact hmono

end OMA.P_mo_131984_c2

open OMA.S_mo_131984_c2 OMA.P_mo_131984_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_131984_c2.main := by
  intro N K hK _ A h b hb
  refine ⟨?_, ?_, ?_⟩
  · ext v
    refine ⟨fun ⟨P, h1, h2, h3, h4⟩ => lower A h b v hb
      ⟨P, h1, h2, h3.mono fun d hd => gram_pos A h d hd, h4⟩, fun hv => ?_⟩
    exact attain_pos A h hK b v hb hv _ fun x hx _ => hx
  · ext v
    refine ⟨lower A h b v hb, fun hv => ?_⟩
    exact attain_pos A h hK b v hb hv _ fun x hx => gram_pos A h _ fun _ => hx
  · ext v
    simp only [Set.mem_univ, iff_true]
    exact attain_all A h hK b v hb
