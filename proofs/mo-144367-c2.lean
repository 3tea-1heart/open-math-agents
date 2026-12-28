import OMAStatements.S_mo_144367_c2

namespace OMA.P_mo_144367_c2

open Matrix Polynomial OMA.S_mo_144367_c2

theorem det_pow_sub_one {r : ℕ} (B : Matrix (Fin r) (Fin r) ℚ) (hB : Irreducible B.charpoly)
    (k : ℕ) (hk : B ^ k ≠ 1) : (B ^ k - 1).det ≠ 0 := by
  by_cases hd : B.charpoly ∣ (X ^ k - 1 : ℚ[X])
  · obtain ⟨q, hq⟩ := hd
    exfalso
    apply hk
    have h := congrArg (aeval B) hq
    simp only [map_sub, map_pow, aeval_X, map_one, map_mul, aeval_self_charpoly, zero_mul] at h
    exact sub_eq_zero.mp h
  · obtain ⟨u, w, h⟩ := (hB.coprime_iff_not_dvd).2 hd
    have h' := congrArg (aeval B) h
    simp only [map_add, map_sub, map_pow, aeval_X, map_one, map_mul, aeval_self_charpoly,
      mul_zero, zero_add] at h'
    intro h0
    have := congrArg det h'
    rw [det_mul, h0, mul_zero, det_one] at this
    exact zero_ne_one this

theorem entries {r : ℕ} (A : Matrix (Fin r) (Fin r) ℤ) (hA : ∀ i j, 1 ≤ A i j)
    (m : ℕ) (hm : 1 ≤ m) : ∀ i j, 1 ≤ (A ^ m) i j := by
  induction m, hm using Nat.le_induction with
  | base => simpa using hA
  | succ m hm ih =>
    intro i j
    rw [pow_succ, mul_apply]
    have h1 : ∀ l ∈ Finset.univ, (0:ℤ) ≤ (A ^ m) i l * A l j := fun l _ =>
      mul_nonneg (by linarith [ih i l]) (by linarith [hA l j])
    have h2 := Finset.single_le_sum h1 (Finset.mem_univ i)
    nlinarith [ih i i, hA i j]

theorem pow_ne_one' {r : ℕ} (hr : 2 ≤ r) (A : Matrix (Fin r) (Fin r) ℤ) (hA : ∀ i j, 1 ≤ A i j)
    (m : ℕ) (hm : 1 ≤ m) : A ^ m ≠ 1 := by
  intro h
  have h1 := entries A hA m hm ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [h, one_apply_ne (by simp)] at h1
  omega

theorem root_det {r : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (c : ℤ) :
    M.charpoly.eval c = (scalar (Fin r) c - M).det := by
  rw [eval_charpoly]

theorem irr_of {r : ℕ} (hr : 2 ≤ r) (hr3 : r ≤ 3) (M : Matrix (Fin r) (Fin r) ℤ)
    (hM : M.det = 1 ∨ M.det = -1) (h1 : M.charpoly.eval 1 ≠ 0) (h2 : M.charpoly.eval (-1) ≠ 0) :
    Irreducible M.charpoly := by
  have hdeg : M.charpoly.natDegree = r := by simp [charpoly_natDegree_eq_dim]
  rw [(charpoly_monic M).irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro c hc
  have hc' : M.charpoly.eval c = 0 := (mem_roots'.1 hc).2
  have hdvd : c ∣ M.charpoly.coeff 0 := by
    have := sub_dvd_eval_sub c 0 M.charpoly
    rw [hc', ← coeff_zero_eq_eval_zero] at this
    simpa using this
  have hu : IsUnit (M.charpoly.coeff 0) := by
    have h := det_eq_sign_charpoly_coeff M
    have h3 : IsUnit M.det := by rcases hM with h | h <;> rw [h] <;> simp
    rw [h] at h3
    exact isUnit_of_mul_isUnit_right h3
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_unit hdvd hu) with h | h
  · exact h1 (h ▸ hc')
  · exact h2 (h ▸ hc')

theorem irr_pow {r : ℕ} (hr : 2 ≤ r) (hr3 : r ≤ 3) (A : Matrix (Fin r) (Fin r) ℤ)
    (hA : ∀ i j, 1 ≤ A i j)
    (hd : A.det = 1 ∨ A.det = -1) (h1 : A.charpoly.eval 1 ≠ 0) (h2 : A.charpoly.eval (-1) ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) : Irreducible (A ^ n).charpoly := by
  have hA' := irr_of hr hr3 A hd h1 h2
  have hQ : Irreducible (A.map (Int.castRingHom ℚ)).charpoly := by
    rw [charpoly_map]
    exact ((charpoly_monic A).irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hA'
  have key : (A ^ (2 * n) - 1).det ≠ 0 := by
    have h := det_pow_sub_one _ hQ (2 * n) (by
      intro h
      apply pow_ne_one' hr A hA (2 * n) (by omega)
      have h3 : (Int.castRingHom ℚ).mapMatrix (A ^ (2 * n)) = (Int.castRingHom ℚ).mapMatrix 1 := by
        rw [map_pow, map_one]; exact h
      exact map_injective (Int.cast_injective (α := ℚ)) h3)
    intro h0
    apply h
    have h4 := (Int.castRingHom ℚ).map_det (A ^ (2 * n) - 1)
    rw [h0, map_zero, map_sub, map_pow, map_one] at h4
    exact h4.symm
  have hf : A ^ (2 * n) - 1 = (A ^ n - 1) * (A ^ n + 1) := by
    rw [two_mul, pow_add]; noncomm_ring
  rw [hf, det_mul] at key
  apply irr_of hr hr3
  · rw [det_pow]; rcases hd with h | h <;> rw [h]
    · simp
    · exact neg_one_pow_eq_or ℤ n
  · rw [root_det]
    intro h
    apply left_ne_zero_of_mul key
    have : A ^ n - 1 = -(scalar (Fin r) (1:ℤ) - A ^ n) := by
      rw [map_one]; abel
    rw [this, det_neg, h, mul_zero]
  · rw [root_det]
    intro h
    apply right_ne_zero_of_mul key
    have : A ^ n + 1 = -(scalar (Fin r) (-1:ℤ) - A ^ n) := by
      rw [map_neg, map_one]; abel
    rw [this, det_neg, h, mul_zero]

theorem det_zpow' {r : ℕ} (M : Matrix (Fin r) (Fin r) ℚ) (m : ℤ) : (M ^ m).det = M.det ^ m := by
  have h := map_zpow' (detMonoidHom : Matrix (Fin r) (Fin r) ℚ →* ℚ)
    (fun x => by simp [det_nonsing_inv]) M m
  simpa using h

theorem indep {r : ℕ} (hr : 2 ≤ r) (A D : Matrix (Fin r) (Fin r) ℤ)
    (hD : D = diagonal (fun _ => (2:ℤ))) (hA : ∀ i j, 1 ≤ A i j)
    (hd : A.det = 1 ∨ A.det = -1) (m n : ℤ)
    (h : (A.map (Int.cast : ℤ → ℚ)) ^ m = (D.map (Int.cast : ℤ → ℚ)) ^ n) : m = 0 ∧ n = 0 := by
  have hdm : ∀ M : Matrix (Fin r) (Fin r) ℤ, (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) :=
    fun M => ((Int.castRingHom ℚ).map_det M).symm
  have hDd : D.det = 2 ^ r := by rw [hD, det_diagonal]; simp
  have hA1 : |(A.det : ℚ)| = 1 := by rcases hd with h | h <;> rw [h] <;> simp
  have hdet := congrArg (fun M => |det M|) h
  simp only [det_zpow', hdm, abs_zpow, hA1, hDd, _root_.one_zpow] at hdet
  have hb : (1:ℚ) < |((2 ^ r : ℤ) : ℚ)| := by
    push_cast
    rw [abs_of_pos (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by omega)
  have hn : n = 0 := (zpow_eq_one_iff_right₀ (by positivity) hb.ne').1 hdet.symm
  refine ⟨?_, hn⟩
  rw [hn, zpow_zero] at h
  have hk : (A.map (Int.cast : ℤ → ℚ)) ^ m.natAbs = 1 := by
    rcases Int.natAbs_eq m with e | e
    · rw [e, zpow_natCast] at h; exact h
    · rw [e, zpow_neg_natCast] at h
      have hu : IsUnit ((A.map (Int.cast : ℤ → ℚ)) ^ m.natAbs).det := by
        rw [det_pow, hdm]
        apply IsUnit.pow
        rcases hd with h | h <;> rw [h] <;> simp
      have h5 := mul_nonsing_inv _ hu
      rwa [h, mul_one] at h5
  by_contra hm
  apply pow_ne_one' hr A hA m.natAbs (by omega)
  have h3 : (Int.castRingHom ℚ).mapMatrix (A ^ m.natAbs) = (Int.castRingHom ℚ).mapMatrix 1 := by
    rw [map_pow, map_one]; exact hk
  exact map_injective (Int.cast_injective (α := ℚ)) h3

theorem berend {r : ℕ} (hr : 2 ≤ r) (hr3 : r ≤ 3) (A D : Matrix (Fin r) (Fin r) ℤ)
    (hD : D = diagonal (fun _ => (2:ℤ))) (hA : ∀ i j, 1 ≤ A i j)
    (hd : A.det = 1 ∨ A.det = -1) (h1 : A.charpoly.eval 1 ≠ 0) (h2 : A.charpoly.eval (-1) ≠ 0) :
    IsBerend (Submonoid.closure {A, D}) := by
  have hAm : A ∈ Submonoid.closure {A, D} := Submonoid.subset_closure (by simp)
  have hDm : D ∈ Submonoid.closure {A, D} := Submonoid.subset_closure (by simp)
  have hDd : D.det = 2 ^ r := by rw [hD, det_diagonal]; simp
  have hAD : A * D = D * A := by
    rw [hD]; exact ((scalar_commute (2:ℤ) (fun x => Commute.all _ x) A).eq).symm
  refine ⟨?_, ?_, ⟨A, hAm, irr_pow hr hr3 A hA hd h1 h2⟩, ?_, ⟨A, hAm, D, hDm, ?_⟩⟩
  · intro x hx y hy
    have hcomm : ∀ a ∈ ({A, D} : Set (Matrix (Fin r) (Fin r) ℤ)), ∀ b ∈
        ({A, D} : Set (Matrix (Fin r) (Fin r) ℤ)), Commute a b := by
      rintro a (rfl | rfl) b (rfl | rfl)
      · exact Commute.refl _
      · exact hAD
      · exact hAD.symm
      · exact Commute.refl _
    have step : ∀ a ∈ ({A, D} : Set (Matrix (Fin r) (Fin r) ℤ)), Commute a y := by
      intro a ha
      induction hy using Submonoid.closure_induction with
      | mem b hb => exact hcomm a ha b hb
      | one => exact Commute.one_right a
      | mul b c _ _ hb hc => exact hb.mul_right hc
    have : Commute x y := by
      induction hx using Submonoid.closure_induction with
      | mem b hb => exact step b hb
      | one => exact Commute.one_left y
      | mul b c _ _ hb hc => exact hb.mul_left hc
    exact this
  · intro x hx
    induction hx using Submonoid.closure_induction with
    | mem b hb =>
      rcases hb with rfl | rfl
      · rcases hd with h | h <;> rw [h] <;> norm_num
      · rw [hDd]; positivity
    | one => simp
    | mul b c _ _ hb hc => rw [det_mul]; exact mul_ne_zero hb hc
  · intro v _ _
    refine ⟨D, hDm, 2, ?_, by norm_num⟩
    rw [hD]
    ext i
    rw [diagonal_map (Int.cast_zero), mulVec_diagonal]
    simp
  · intro m n h
    exact indep hr A D hD hA hd m n h

end OMA.P_mo_144367_c2

open Matrix Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_144367_c2.main := by
  constructor
  · apply OMA.P_mo_144367_c2.berend (by norm_num) (by norm_num)
    · decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · right; decide
    · rw [OMA.P_mo_144367_c2.root_det]; decide
    · rw [OMA.P_mo_144367_c2.root_det]; decide
  · apply OMA.P_mo_144367_c2.berend (by norm_num) (by norm_num)
    · decide
    · intro i j; fin_cases i <;> fin_cases j <;> decide
    · left; decide
    · rw [OMA.P_mo_144367_c2.root_det]; decide
    · rw [OMA.P_mo_144367_c2.root_det]; decide
