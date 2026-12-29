import OMAStatements.S_mo_145028_c2

namespace OMA.P_mo_145028_c2

open Matrix Filter Topology OMA.S_mo_145028_c2

variable {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}

lemma psd_nonneg (h : X.PosSemidef) (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ X *ᵥ v := by
  simpa using h.dotProduct_mulVec_nonneg v

lemma lam_eq (h : X.PosSemidef) {v : Fin n → ℝ} {lam : ℝ} (hv : IsFeasible X v lam) :
    lam = v ⬝ᵥ X *ᵥ v := by
  obtain ⟨h0, h1, h2⟩ := hv
  have h2' : ∀ i, max ((X *ᵥ v) i) 0 = lam * v i := fun i => congrFun h2 i
  have hq := psd_nonneg h v
  have hl : 0 ≤ lam := by
    have : 0 ≤ ∑ i, v i * (lam * v i) := Finset.sum_nonneg fun i _ =>
      mul_nonneg (h0 i) (h2' i ▸ le_max_right _ _)
    have e : ∑ i, v i * (lam * v i) = lam * (v ⬝ᵥ v) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, h1] at this
    linarith
  rcases hl.eq_or_lt with hl | hl
  · have : v ⬝ᵥ X *ᵥ v ≤ 0 := Finset.sum_nonpos fun i _ => by
      have h3 := h2' i
      have h4 := le_max_left ((X *ᵥ v) i) 0
      rw [h3, ← hl, zero_mul] at h4
      exact mul_nonpos_of_nonneg_of_nonpos (h0 i) h4
    linarith
  · have e : v ⬝ᵥ X *ᵥ v = lam * (v ⬝ᵥ v) := by
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases (h0 i).eq_or_lt with hi | hi
      · have hi' : v i = 0 := hi.symm
        simp [hi']
      · have h3 := h2' i
        have h5 : 0 < lam * v i := mul_pos hl hi
        have h6 : (X *ᵥ v) i = lam * v i := by
          rcases max_choice ((X *ᵥ v) i) 0 with h7 | h7 <;> rw [h7] at h3 <;> linarith
        change v i * (X *ᵥ v) i = _
        rw [h6]; ring
    rw [e, h1, mul_one]

lemma expand (h : X.PosSemidef) (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (v + Pi.single i t) ⬝ᵥ X *ᵥ (v + Pi.single i t)
      = v ⬝ᵥ X *ᵥ v + 2 * t * (X *ᵥ v) i + t ^ 2 * X i i := by
  have hs : X.transpose = X := by simpa using h.isHermitian.eq
  have e1 : v ⬝ᵥ X *ᵥ (Pi.single i t) = t * (X *ᵥ v) i := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, dotProduct_single, mul_comm]
  have e2 : (X *ᵥ (Pi.single i t)) i = t * X i i := by
    simp [mulVec, dotProduct_single, mul_comm]
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, e1, single_dotProduct,
    single_dotProduct, e2]
  ring

lemma expand1 (v : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    (v + Pi.single i t) ⬝ᵥ (v + Pi.single i t) = v ⬝ᵥ v + 2 * t * v i + t ^ 2 := by
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_single, single_dotProduct,
    single_dotProduct]
  simp
  ring

lemma feas_of_max (h : X.PosSemidef) {v : Fin n → ℝ} (h0 : 0 ≤ v) (h1 : v ⬝ᵥ v = 1)
    (hm : ∀ w : Fin n → ℝ, 0 ≤ w → w ⬝ᵥ w = 1 → w ⬝ᵥ X *ᵥ w ≤ v ⬝ᵥ X *ᵥ v) :
    IsFeasible X v (v ⬝ᵥ X *ᵥ v) := by
  refine ⟨h0, h1, ?_⟩
  set l := v ⬝ᵥ X *ᵥ v with hl
  have hl0 : 0 ≤ l := psd_nonneg h v
  have hs : ∀ w : Fin n → ℝ, 0 ≤ w → w ⬝ᵥ X *ᵥ w ≤ l * (w ⬝ᵥ w) := by
    intro w hw
    have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    rcases hww.eq_or_lt with h3 | h3
    · have : w = 0 := dotProduct_self_eq_zero.1 h3.symm
      simp [this]
    · have hr : 0 < √(w ⬝ᵥ w) := Real.sqrt_pos.2 h3
      have hr2 : √(w ⬝ᵥ w) * √(w ⬝ᵥ w) = w ⬝ᵥ w := Real.mul_self_sqrt hww
      have h4 := hm ((√(w ⬝ᵥ w))⁻¹ • w) (smul_nonneg (inv_nonneg.2 hr.le) hw) (by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
          hr2, inv_mul_cancel₀ h3.ne'])
      rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← mul_inv, hr2, inv_mul_le_iff₀ h3] at h4
      linarith
  have key : ∀ i t, 0 ≤ v i + t → 2 * t * ((X *ᵥ v) i - l * v i) + t ^ 2 * (X i i - l) ≤ 0 := by
    intro i t ht
    have := hs (v + Pi.single i t) (by
      intro j
      by_cases hj : j = i
      · subst hj; simpa using ht
      · simpa [hj] using h0 j)
    rw [expand h, expand1, h1] at this
    nlinarith
  have up : ∀ i, (X *ᵥ v) i ≤ l * v i := by
    intro i
    by_contra hc
    push Not at hc
    set d := (X *ᵥ v) i - l * v i with hd
    have hd0 : 0 < d := by linarith
    have hvi : 0 ≤ v i := h0 i
    have hk : 0 < |X i i - l| + 1 := by positivity
    have h5 := key i (d / (|X i i - l| + 1)) (by positivity)
    have h6 : (d / (|X i i - l| + 1)) * (|X i i - l| + 1) = d := div_mul_cancel₀ _ hk.ne'
    have h7 : 0 < d / (|X i i - l| + 1) := by positivity
    generalize d / (|X i i - l| + 1) = t at h5 h6 h7
    have h8 := neg_abs_le (X i i - l)
    nlinarith [mul_pos h7 hd0, mul_pos h7 h7, mul_le_mul_of_nonneg_left h8 (sq_nonneg t)]
  have lo : ∀ i, 0 < v i → l * v i ≤ (X *ᵥ v) i := by
    intro i hi
    by_contra hc
    push Not at hc
    set d := l * v i - (X *ᵥ v) i with hd
    have hd0 : 0 < d := by linarith
    have hk : 0 < |X i i - l| + 1 := by positivity
    have h7 : 0 < min (v i) (d / (|X i i - l| + 1)) := lt_min hi (by positivity)
    have h9 : min (v i) (d / (|X i i - l| + 1)) * (|X i i - l| + 1) ≤ d := by
      rw [← le_div_iff₀ hk]; exact min_le_right _ _
    have h10 := min_le_left (v i) (d / (|X i i - l| + 1))
    generalize min (v i) (d / (|X i i - l| + 1)) = t at h7 h9 h10
    have h5 := key i (-t) (by linarith)
    have h8 := neg_abs_le (X i i - l)
    have h11 : (X *ᵥ v) i - l * v i = -d := by rw [hd]; ring
    rw [h11] at h5
    nlinarith [mul_pos h7 hd0, mul_pos h7 h7, mul_le_mul_of_nonneg_left h8 (sq_nonneg t),
      mul_le_mul_of_nonneg_left h9 h7.le]
  funext i
  change max ((X *ᵥ v) i) 0 = l * v i
  rcases (h0 i).eq_or_lt with hi | hi
  · have hi' : v i = 0 := hi.symm
    have := up i
    rw [hi', mul_zero] at this ⊢
    exact max_eq_right this
  · rw [le_antisymm (up i) (lo i hi)]
    exact max_eq_left (mul_nonneg hl0 hi.le)

lemma exists_max (hn : 0 < n) (X : Matrix (Fin n) (Fin n) ℝ) :
    ∃ v : Fin n → ℝ, 0 ≤ v ∧ v ⬝ᵥ v = 1 ∧
      ∀ w : Fin n → ℝ, 0 ≤ w → w ⬝ᵥ w = 1 → w ⬝ᵥ X *ᵥ w ≤ v ⬝ᵥ X *ᵥ v := by
  have hc : IsCompact {v : Fin n → ℝ | 0 ≤ v ∧ v ⬝ᵥ v = 1} := by
    refine (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)
    · rintro v ⟨h0, h1⟩
      refine ⟨h0, fun i => ?_⟩
      have : v i * v i ≤ v ⬝ᵥ v :=
        Finset.single_le_sum (f := fun i => v i * v i) (fun i _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      change v i ≤ 1
      nlinarith
  obtain ⟨v, hv, hm⟩ := hc.exists_isMaxOn (f := fun v => v ⬝ᵥ X *ᵥ v)
    ⟨Pi.single ⟨0, hn⟩ 1, by
      refine ⟨Pi.single_nonneg.2 zero_le_one, by simp⟩⟩
    (by unfold mulVec dotProduct; fun_prop)
  exact ⟨v, hv.1, hv.2, fun w h0 h1 => hm ⟨h0, h1⟩⟩

lemma part1 (hn : 0 < n) (h : X.PosSemidef) :
      (∃ v lam, IsSolution X v lam) ∧
      ∀ v lam, IsSolution X v lam ↔
        (0 ≤ v ∧ v ⬝ᵥ v = 1 ∧ lam = v ⬝ᵥ X *ᵥ v ∧
          ∀ w : Fin n → ℝ, 0 ≤ w → w ⬝ᵥ w = 1 → w ⬝ᵥ X *ᵥ w ≤ v ⬝ᵥ X *ᵥ v) := by
  obtain ⟨m, m0, m1, mm⟩ := exists_max hn X
  have back : ∀ v : Fin n → ℝ, 0 ≤ v → v ⬝ᵥ v = 1 →
      (∀ w : Fin n → ℝ, 0 ≤ w → w ⬝ᵥ w = 1 → w ⬝ᵥ X *ᵥ w ≤ v ⬝ᵥ X *ᵥ v) →
      IsSolution X v (v ⬝ᵥ X *ᵥ v) := fun v h0 h1 hm =>
    ⟨feas_of_max h h0 h1 hm, fun w mu hw => by
      rw [lam_eq h hw]; exact hm w hw.1 hw.2.1⟩
  refine ⟨⟨m, _, back m m0 m1 mm⟩, fun v lam => ⟨fun hv => ?_, ?_⟩⟩
  · have e := lam_eq h hv.1
    refine ⟨hv.1.1, hv.1.2.1, e, fun w h0 h1 => ?_⟩
    rw [← e]
    exact (mm w h0 h1).trans (hv.2 m _ (back m m0 m1 mm).1)
  · rintro ⟨h0, h1, rfl, hm⟩
    exact back v h0 h1 hm

/-- The matrix of the counterexample. -/
def A : Matrix (Fin 3) (Fin 3) ℝ := !![5, -3, -3; -3, 2, 2; -3, 2, 2]

lemma A_psd : A.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  · intro x
    simp only [A, dotProduct, mulVec, Fin.sum_univ_three, star_trivial, Pi.star_apply]
    simp
    nlinarith [sq_nonneg (5 * x 0 - 3 * (x 1 + x 2)), sq_nonneg (x 1 + x 2)]

lemma A_apply (v : Fin 3 → ℝ) : A *ᵥ v =
    ![5 * v 0 - 3 * (v 1 + v 2), 2 * (v 1 + v 2) - 3 * v 0, 2 * (v 1 + v 2) - 3 * v 0] := by
  funext i
  fin_cases i <;> simp [A, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- The limit of the iteration. -/
noncomputable def limVec : Fin 3 → ℝ := ![0, (√2)⁻¹, (√2)⁻¹]

lemma step_eq (v : Fin 3 → ℝ) (h0 : 0 ≤ v) (h : 5 * v 0 < 3 * (v 1 + v 2)) :
    step A v = limVec := by
  have a0 : 0 ≤ v 0 := h0 0
  have hy : 0 < 2 * (v 1 + v 2) - 3 * v 0 := by linarith
  have hp : pos (A *ᵥ v) = (2 * (v 1 + v 2) - 3 * v 0) • ![0, 1, 1] := by
    rw [A_apply]
    funext i
    fin_cases i
    · simp [pos]; linarith
    · simp [pos]; linarith
    · simp [pos]; linarith
  unfold step
  rw [hp]
  generalize 2 * (v 1 + v 2) - 3 * v 0 = y at hy
  have e : (y • ![0, 1, 1] : Fin 3 → ℝ) ⬝ᵥ (y • ![0, 1, 1]) = y ^ 2 * 2 := by
    simp [dotProduct, Fin.sum_univ_three]; ring
  rw [e, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq hy.le]
  funext i
  fin_cases i <;> simp [limVec] <;> field_simp

lemma s2 : (0 : ℝ) < (√2)⁻¹ := by positivity

lemma s2s : (√2 : ℝ)⁻¹ * (√2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma lim_nonneg : 0 ≤ limVec := by
  intro i
  have := s2.le
  fin_cases i <;> simp [limVec]

lemma lim_feas : IsFeasible A limVec 4 := by
  refine ⟨lim_nonneg, ?_, ?_⟩
  · simp only [limVec, dotProduct, Fin.sum_univ_three]
    simp only [cons_val_zero, cons_val_one, cons_val]
    rw [s2s]; norm_num
  · have := s2
    rw [A_apply]
    generalize hs : (√2 : ℝ)⁻¹ = s at this
    funext i
    fin_cases i
    · simp [pos, limVec, hs]; linarith
    · simp [pos, limVec, hs]
      rw [max_eq_left (by linarith)]; ring
    · simp [pos, limVec, hs]
      rw [max_eq_left (by linarith)]; ring

lemma e_feas : IsFeasible A ![1, 0, 0] 5 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · simp [dotProduct, Fin.sum_univ_three]
  · rw [A_apply]
    funext i; fin_cases i <;> simp [pos]

end OMA.P_mo_145028_c2

open OMA.P_mo_145028_c2 OMA.S_mo_145028_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_145028_c2.main := by
  refine ⟨fun n X hn h => part1 hn h, A, A_psd, {v | 5 * v 0 < 3 * (v 1 + v 2)}, limVec,
    isOpen_lt (by fun_prop) (by fun_prop), ?_, ?_, ⟨4, lim_feas⟩, ?_⟩
  · have : (0 : ℝ) < (√3)⁻¹ := by positivity
    change 5 * (√3 : ℝ)⁻¹ < 3 * ((√3)⁻¹ + (√3)⁻¹)
    linarith
  · intro v hv h0
    have hl : step A limVec = limVec := step_eq limVec lim_nonneg (by
      have := s2
      simp [limVec])
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [Function.iterate_succ_apply, step_eq v h0 hv, Function.iterate_fixed hl]
  · intro mu hmu
    have h1 := lam_eq A_psd hmu.1
    have h2 := lam_eq A_psd lim_feas
    have h3 := hmu.2 _ _ e_feas
    linarith
