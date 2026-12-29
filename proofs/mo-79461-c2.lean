import OMAStatements.S_mo_79461_c2

open scoped ComplexOrder Pointwise

namespace OMA.P_mo_79461_c2

open OMA.S_mo_79461_c2

/-- Real matrices close to a positive multiple of diag(1, ..., n). -/
def K (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {A | ∃ s : ℝ, 0 < s ∧ ∃ E : Matrix (Fin n) (Fin n) ℝ, (∀ i j, |E i j| ≤ s * (1 / (16 * n))) ∧
    A = Matrix.of fun (i j : Fin n) => (((if i = j then s * ((i : ℕ) + 1) else 0) + E i j : ℝ) : ℂ)}

lemma row_bound {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (E : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ i j, |E i j| ≤ s * (1 / (16 * n))) (u : Fin n → ℂ) (M : ℝ)
    (hu : ∀ j, ‖u j‖ ≤ M) (i : Fin n) : ‖∑ j, (E i j : ℂ) * u j‖ ≤ s / 16 * M := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM : 0 ≤ M := (norm_nonneg _).trans (hu i)
  calc ‖∑ j, (E i j : ℂ) * u j‖ ≤ ∑ j : Fin n, s * (1 / (16 * n)) * M := by
        refine norm_sum_le_of_le _ fun j _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hE i j) (hu j) (norm_nonneg _) (by positivity)
    _ = s / 16 * M := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

lemma eig {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs : 0 < s) (E : Matrix (Fin n) (Fin n) ℝ)
    (hE : ∀ i j, |E i j| ≤ s * (1 / (16 * n))) (z : ℂ) (w : Fin n → ℂ) (hw : w ≠ 0)
    (h : ∀ i : Fin n, ((s * ((i : ℕ) + 1) : ℝ) : ℂ) * w i + ∑ j, (E i j : ℂ) * w j = z * w i) :
    ∃ r : ℝ, 0 < r ∧ z = r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => ‖w i‖)
  have hwk : w k ≠ 0 := by
    intro h0
    apply hw
    funext i
    have := hk i
    simp only [h0, norm_zero] at this
    simpa using le_antisymm this (norm_nonneg _)
  -- normalise
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℂ, v = fun i => w i / w k := ⟨_, rfl⟩
  have hvk : v k = 1 := by simp [hv, hwk]
  have hv1 : ∀ i, ‖v i‖ ≤ 1 := by
    intro i
    simp only [hv, norm_div]
    exact div_le_one_of_le₀ (hk i) (norm_nonneg _)
  have h1 : ∀ i : Fin n, ((s * ((i : ℕ) + 1) : ℝ) : ℂ) * v i + ∑ j, (E i j : ℂ) * v j = z * v i := by
    intro i
    have := congrArg (fun x => x / w k) (h i)
    simp only [add_div, Finset.sum_div, mul_div_assoc] at this
    simpa [hv] using this
  have h2 : ∀ i : Fin n, ((s * ((i : ℕ) + 1) : ℝ) : ℂ) * star (v i) + ∑ j, (E i j : ℂ) * star (v j)
      = star z * star (v i) := by
    intro i
    have := congrArg star (h1 i)
    simpa [star_add, star_sum, star_mul', mul_comm] using this
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℂ, u = fun i => v i - star (v i) := ⟨_, rfl⟩
  have huk : u k = 0 := by simp [hu, hvk]
  have h3 : ∀ i : Fin n, (((s * ((i : ℕ) + 1) : ℝ) : ℂ) - z) * u i
      = (z - star z) * star (v i) - ∑ j, (E i j : ℂ) * u j := by
    intro i
    have e : ∑ j, (E i j : ℂ) * u j = ∑ j, (E i j : ℂ) * v j - ∑ j, (E i j : ℂ) * star (v j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [hu]; ring
    rw [e]
    simp only [hu]
    linear_combination h1 i - h2 i
  obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖u i‖)
  have hzk : ‖z - ((s * ((k : ℕ) + 1) : ℝ) : ℂ)‖ ≤ s / 16 := by
    have e : z - ((s * ((k : ℕ) + 1) : ℝ) : ℂ) = ∑ j, (E k j : ℂ) * v j := by
      have := h1 k
      rw [hvk] at this
      linear_combination -this
    rw [e]
    simpa using row_bound hn hs E hE v 1 hv1 k
  have hzz : ‖z - star z‖ ≤ s / 16 * ‖u m‖ := by
    have e : z - star z = ∑ j, (E k j : ℂ) * u j := by
      have := h3 k
      rw [huk, hvk] at this
      simp only [star_one] at this
      linear_combination -this
    rw [e]
    exact row_bound hn hs E hE u _ hm k
  have hum : ‖u m‖ = 0 := by
    by_cases hmk : m = k
    · rw [hmk, huk, norm_zero]
    · have hd : s - s / 16 ≤ ‖((s * ((m : ℕ) + 1) : ℝ) : ℂ) - z‖ := by
        have a1 : s ≤ ‖((s * ((m : ℕ) + 1) : ℝ) : ℂ) - ((s * ((k : ℕ) + 1) : ℝ) : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
          have e : s * ((m : ℕ) + 1) - s * ((k : ℕ) + 1) = s * (((m : ℕ) : ℝ) - ((k : ℕ) : ℝ)) := by
            ring
          rw [e, abs_mul, abs_of_pos hs]
          have : (1 : ℝ) ≤ |((m : ℕ) : ℝ) - ((k : ℕ) : ℝ)| := by
            have h0 : ((m : ℕ) : ℤ) - ((k : ℕ) : ℤ) ≠ 0 := by
              intro h0
              apply hmk
              ext
              omega
            have := Int.one_le_abs h0
            exact_mod_cast this
          nlinarith
        have a2 := norm_sub_le_norm_sub_add_norm_sub (((s * ((m : ℕ) + 1) : ℝ) : ℂ)) z
          ((s * ((k : ℕ) + 1) : ℝ) : ℂ)
        linarith
      have a3 : ‖((s * ((m : ℕ) + 1) : ℝ) : ℂ) - z‖ * ‖u m‖
          ≤ s / 16 * ‖u m‖ + s / 16 * ‖u m‖ := by
        rw [← norm_mul, h3 m]
        refine (norm_sub_le _ _).trans (add_le_add ?_ (row_bound hn hs E hE u _ hm m))
        rw [norm_mul, norm_star]
        calc ‖z - star z‖ * ‖v m‖ ≤ ‖z - star z‖ * 1 :=
              mul_le_mul_of_nonneg_left (hv1 m) (norm_nonneg _)
          _ ≤ _ := by rw [mul_one]; exact hzz
      have a4 := mul_le_mul_of_nonneg_right hd (norm_nonneg (u m))
      have a5 : s * ‖u m‖ ≤ 0 := by
        have := mul_nonneg hs.le (norm_nonneg (u m))
        nlinarith
      have := norm_nonneg (u m)
      nlinarith
  have hreal : z = (z.re : ℂ) := by
    rw [hum, mul_zero] at hzz
    have : z - star z = 0 := norm_le_zero_iff.mp hzz
    exact (Complex.conj_eq_iff_re.mp (sub_eq_zero.mp this).symm).symm
  refine ⟨z.re, ?_, hreal⟩
  have b1 := (Complex.abs_re_le_norm _).trans hzk
  rw [Complex.sub_re, Complex.ofReal_re] at b1
  have b2 := (abs_le.mp b1).1
  have : (0 : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma K_spec {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℂ} (hA : A ∈ K n) {z : ℂ}
    (hz : z ∈ spectrum ℂ A) : ∃ r : ℝ, 0 < r ∧ z = r := by
  obtain ⟨s, hs, E, hE, rfl⟩ := hA
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have h1 := hw.apply_eq_smul
  refine eig hn hs E hE z w hw.2 fun i => ?_
  have h2 := congrFun h1 i
  simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
    smul_eq_mul, Complex.ofReal_add, add_mul, Finset.sum_add_distrib] at h2
  rw [← h2]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

lemma K_of {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) ℝ) :
    ∃ A ∈ K n, ∃ B ∈ K n, A - B = M.map Complex.ofReal := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ i, ∑ j, |M i j| := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hle : ∀ i j, |M i j| ≤ T := by
    intro i j
    rw [hT]
    exact (Finset.single_le_sum (f := fun j => |M i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |M i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hs : 0 < (T + 1) * (16 * n) := by positivity
  refine ⟨_, ⟨_, hs, M, ?_, rfl⟩, _, ⟨_, hs, 0, ?_, rfl⟩, ?_⟩
  · intro i j
    have : (T + 1) * (16 * n) * (1 / (16 * n)) = T + 1 := by field_simp
    rw [this]
    linarith [hle i j]
  · intro i j
    simp only [Matrix.zero_apply, abs_zero]
    positivity
  · ext i j
    simp

lemma K_props {n : ℕ} (hn : 1 ≤ n) : HasProperties (K n) where
  add_mem := by
    rintro _ ⟨s, hs, E, hE, rfl⟩ _ ⟨s', hs', E', hE', rfl⟩
    refine ⟨s + s', by positivity, E + E', fun i j => ?_, ?_⟩
    · rw [Matrix.add_apply, add_mul]
      exact (abs_add_le _ _).trans (add_le_add (hE i j) (hE' i j))
    · ext i j
      simp only [Matrix.add_apply, Matrix.of_apply]
      rw [← Complex.ofReal_add]
      congr 1
      split_ifs <;> ring
  smul_mem := by
    rintro r hr _ ⟨s, hs, E, hE, rfl⟩
    refine ⟨r * s, by positivity, r • E, fun i j => ?_, ?_⟩
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hE i j) hr.le
    · ext i j
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [← Complex.ofReal_mul]
      congr 1
      split_ifs <;> ring
  spectrum_nonneg := by
    intro A hA
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun z hz => ?_, ?_⟩
    · obtain ⟨r, hr, h⟩ := K_spec hn hA hz
      exact ⟨r, hr.le, h⟩
    · obtain ⟨z, hz⟩ := spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A
      obtain ⟨r, hr, h⟩ := K_spec hn hA hz
      exact ⟨z, hz, by rw [h]; exact_mod_cast hr.ne'⟩
  span := by
    refine Set.eq_univ_of_forall fun X => ?_
    obtain ⟨A, hA, B, hB, h1⟩ := K_of hn (X.map Complex.re)
    obtain ⟨D, hD, F, hF, h2⟩ := K_of hn (X.map Complex.im)
    have : X = A + -B + Complex.I • D + -(Complex.I • F) := by
      have e : A + -B + Complex.I • D + -(Complex.I • F) = (A - B) + Complex.I • (D - F) := by
        rw [smul_sub]; abel
      rw [e, h1, h2]
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [mul_comm, Complex.re_add_im]
    rw [this]
    exact Set.add_mem_add (Set.add_mem_add (Set.add_mem_add hA (Set.neg_mem_neg.mpr hB))
      (Set.smul_mem_smul_set hD)) (Set.neg_mem_neg.mpr (Set.smul_mem_smul_set hF))

lemma K_not {n : ℕ} (hn : 2 ≤ n) (t : (Matrix (Fin n) (Fin n) ℂ)ˣ) : ¬ K n ⊆ conjP n t := by
  intro h
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) ℝ,
      M = Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1 := ⟨_, rfl⟩
  obtain ⟨A, hA, B, hB, hAB⟩ := K_of (by omega : 1 ≤ n) M
  obtain ⟨A', hA', rfl⟩ := h hA
  obtain ⟨B', hB', rfl⟩ := h hB
  have hH : (A' - B').IsHermitian := hA'.1.isHermitian.sub hB'.1.isHermitian
  have hMM : M.map Complex.ofReal * M.map Complex.ofReal = 0 := by
    have : M * M = 0 := by
      rw [hM]
      exact Matrix.single_mul_single_of_ne _ _ _ _ (by simp) _
    have h2 := Matrix.map_mul (L := M) (M := M) (f := Complex.ofRealHom)
    rw [this] at h2
    have h3 : (M.map ⇑Complex.ofRealHom) = M.map Complex.ofReal := rfl
    rw [h3] at h2
    rw [← h2]
    ext i j
    simp
  have hN : t.val * (A' - B') * t.inv = M.map Complex.ofReal := by
    rw [← hAB]; noncomm_ring
  have hN2 : A' - B' = t.inv * M.map Complex.ofReal * t.val := by
    rw [← hN]
    have : t.inv * (t.val * (A' - B') * t.inv) * t.val
      = (t.inv * t.val) * (A' - B') * (t.inv * t.val) := by noncomm_ring
    rw [this, t.inv_val, one_mul, mul_one]
  have hsq : (A' - B').conjTranspose * (A' - B') = 0 := by
    rw [hH.eq, hN2]
    have : t.inv * M.map Complex.ofReal * t.val * (t.inv * M.map Complex.ofReal * t.val)
      = t.inv * M.map Complex.ofReal * (t.val * t.inv) * M.map Complex.ofReal * t.val := by
      noncomm_ring
    rw [this, t.val_inv, mul_one, mul_assoc t.inv, hMM, mul_zero, zero_mul]
  have h0 := Matrix.conjTranspose_mul_self_eq_zero.mp hsq
  rw [h0, mul_zero, zero_mul] at hN
  have := congrFun (congrFun hN ⟨0, by omega⟩) ⟨1, by omega⟩
  simp [hM] at this

lemma one_sub (C : Set (Matrix (Fin 1) (Fin 1) ℂ)) (hC : HasProperties C) : C ⊆ conjP 1 1 := by
  intro A hA
  have hd : A = algebraMap ℂ _ (A 0 0) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.algebraMap_matrix_apply]
  obtain ⟨h1, z, hz, hz0⟩ := hC.spectrum_nonneg A hA
  rw [hd, spectrum.scalar_eq] at h1 hz
  obtain ⟨r, hr, h⟩ := h1 _ rfl
  have hz' : z = A 0 0 := hz
  refine ⟨A, ⟨?_, ?_⟩, by simp⟩
  · have : A = Matrix.diagonal fun _ => (r : ℂ) := by
      rw [← h]
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [this]
    exact Matrix.PosSemidef.diagonal fun _ => by simpa using hr
  · rintro rfl
    exact hz0 (by simpa using hz')

end OMA.P_mo_79461_c2

theorem OMA.solution : type_of% @OMA.S_mo_79461_c2.main := by
  intro n hn
  constructor
  · rintro ⟨C, hC, h⟩
    by_contra h2
    obtain rfl : n = 1 := by omega
    exact h 1 (OMA.P_mo_79461_c2.one_sub C hC)
  · intro h2
    exact ⟨OMA.P_mo_79461_c2.K n, OMA.P_mo_79461_c2.K_props hn, OMA.P_mo_79461_c2.K_not h2⟩
