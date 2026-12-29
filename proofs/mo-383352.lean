import OMAStatements.S_mo_383352

section

open OMA.S_mo_383352

private def A0 : Matrix (Fin 3) (Fin 3) ℚ :=
  !![0, 2, -2; 0, 0, 0; 0, 1, 0]

private def gHom : ℚˣ →* Matrix.GeneralLinearGroup (Fin 3) ℚ :=
  Units.map ⟨⟨fun u => 1 + ((u - 1) / 5) • !![0, 0, 0; 0, 4, 2; 0, 2, 1], by simp⟩, fun u v => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring⟩

private lemma of_int (N : Matrix (Fin 3) (Fin 3) ℤ) : MapsIntToInt (N.map (↑)) :=
  fun v => ⟨N.mulVec v, funext fun i => ((Int.castRingHom ℚ).map_mulVec N v i).symm⟩

private lemma int_entries {M : Matrix (Fin 3) (Fin 3) ℚ} (h : MapsIntToInt M) (i j : Fin 3) :
    ∃ z : ℤ, M i j = z := by
  obtain ⟨w, hw⟩ := h (Pi.single j 1)
  exact ⟨w i, by simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun hw i⟩

private lemma mem (u : ℚˣ) (t : ℚ) (B : Matrix (Fin 3) (Fin 3) ℤ)
    (hB : ((gHom u)⁻¹).val * A0 * (gHom u).val = t⁻¹ • B.map (↑)) (ht : t ≠ 0)
    (a b : ℤ) (h1 : a * B 2 1 + b * B 0 2 = 1) (v : Fin 3 → ℤ) (k : ℤ)
    (hv : B.mulVec v = Pi.single 0 k) : k ∈ TargetSet A0 gHom.range := by
  refine ⟨_, ⟨u, rfl⟩, t, ⟨ht, ?_, fun s hs h => ?_⟩, v, ?_⟩
  · rw [hB, smul_inv_smul₀ ht]
    exact of_int B
  · rw [hB, smul_smul, ← div_eq_mul_inv] at h
    obtain ⟨x, hx⟩ := int_entries h 2 1
    obtain ⟨y, hy⟩ := int_entries h 0 2
    simp at hx hy
    have h2 : s / t = (a * x + b * y : ℤ) := by
      have e : (a : ℚ) * B 2 1 + b * B 0 2 = 1 := mod_cast h1
      push_cast
      linear_combination -(s / t) * e + (a : ℚ) * hx + (b : ℚ) * hy
    have h3 : (1 : ℚ) ≤ |s / t| := by
      rw [h2]
      exact_mod_cast Int.one_le_abs (show a * x + b * y ≠ 0 from fun h0 => by simp [h0, hs, ht] at h2)
    rwa [abs_div, one_le_div (abs_pos.2 ht)] at h3
  · rw [hB, smul_inv_smul₀ ht]
    exact funext fun i => ((Int.castRingHom ℚ).map_mulVec B v i).symm.trans (by simp [hv, Pi.single_apply])

private lemma one_notMem : (1 : ℤ) ∉ TargetSet A0 gHom.range := by
  rintro ⟨g, ⟨u, rfl⟩, t, ht, v, hv⟩
  have hu : u.val = u.val.num / (u.val.den : ℤ) := by simp [Rat.num_div_den]
  have hp : u.val.num ≠ 0 := Rat.num_ne_zero.2 u.ne_zero
  have hq : 0 < (u.val.den : ℤ) := mod_cast u.val.pos
  have hcop := Rat.isCoprime_num_den u.val
  generalize u.val.num = p at hu hp hcop
  generalize (u.val.den : ℤ) = q at hu hq hcop
  let N : Matrix (Fin 3) (Fin 3) ℤ :=
    !![0, 10 * p * (3 * q + 2 * p), 10 * p * (p - 6 * q);
      0, 2 * (q - p) * (q + 4 * p), -4 * (q - p) ^ 2;
      0, (q + 4 * p) ^ 2, -2 * (q - p) * (q + 4 * p)]
  have hN : (25 * p * q : ℚ) • (((gHom u)⁻¹).val * A0 * (gHom u).val) = N.map (↑) := by
    have : (p : ℚ) ≠ 0 := mod_cast hp
    have : (q : ℚ) ≠ 0 := mod_cast hq.ne'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N, gHom, A0, hu, Matrix.mul_apply, Fin.sum_univ_three] <;>
      field_simp <;> ring
  obtain ⟨D, hD⟩ : ∃ D : ℤ, (25 * p * q : ℚ) = D * t := by
    generalize (25 * p * q : ℚ) = s at hN ⊢
    refine ⟨⌊s / t⌋, by_contra fun hne => ?_⟩
    have h := ht.2.2 _ (sub_ne_zero.2 hne) fun w => by
      obtain ⟨a, ha⟩ := of_int N w
      obtain ⟨b, hb⟩ := ht.2.1 w
      refine ⟨a - ⌊s / t⌋ • b, ?_⟩
      rw [sub_smul, mul_smul, Matrix.sub_mulVec, hN, Matrix.smul_mulVec, ha, hb]
      ext i
      simp
    rw [show s - ⌊s / t⌋ * t = Int.fract (s / t) * t by
      rw [Int.fract, sub_mul, div_mul_cancel₀ s ht.1], abs_mul, Int.abs_fract] at h
    exact h.not_gt (mul_lt_of_lt_one_left (abs_pos.2 ht.1) (Int.fract_lt_one _))
  have hd : ∀ i j, D ∣ N i j := fun i j => by
    obtain ⟨z, hz⟩ := int_entries ht.2.1 i j
    have := congrFun₂ hN i j
    rw [hD, mul_smul, Matrix.smul_apply, hz] at this
    exact ⟨z, by simp at this; exact_mod_cast this.symm⟩
  have e : (N.map (↑)).mulVec (fun i => (v i : ℚ)) = (D : ℚ) • Pi.single 0 1 := by
    rw [← hN, hD, mul_smul, Matrix.smul_mulVec, hv, Int.cast_one]
  have h0 := congrFun e 0
  have h1 := congrFun e 1
  have h2 := congrFun e 2
  simp [N, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at h0 h1 h2
  have huv : ((q : ℚ) + 4 * p) * v 1 - 2 * (q - p) * v 2 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (show 5 * (q : ℚ) ≠ 0 by positivity)
    linear_combination h2 + 2 * h1
  have h50 : 50 * p ^ 2 ∣ D := ⟨-(v 2 + 2 * v 1),
    Int.cast_injective (α := ℚ) (by push_cast; linear_combination -h0 + 30 * p * huv)⟩
  have h25 : 25 * p * q ∣ D := ⟨-(2 * v 2 - v 1),
    Int.cast_injective (α := ℚ) (by push_cast; linear_combination -h0 + 5 * p * huv)⟩
  have h100 : D ∣ 100 := by
    obtain ⟨a, b, h⟩ := hcop.pow (m := 2) (n := 2)
    rw [show (100 : ℤ) = a * (4 * N 2 1 - 4 * N 1 1 - N 1 2) +
        b * (4 * N 2 1 + 16 * N 1 1 - 16 * N 1 2) by simp [N]; linear_combination -100 * h]
    apply_rules [hd, dvd_sub, dvd_add, dvd_mul_of_dvd_right]
  have := Int.le_of_dvd (by norm_num) (h50.trans h100)
  have : -1 ≤ p := by nlinarith
  have : p ≤ 1 := by nlinarith
  have h21 := h50.trans (hd 2 1)
  have h02 := h25.trans (hd 0 2)
  simp [N] at h21 h02
  obtain rfl | rfl : p = 1 ∨ p = -1 := by omega
  all_goals
    have := Int.le_of_dvd (by norm_num) (show 25 * q ∣ 100 by simpa using h25.trans h100)
    have : q ≤ 4 := by omega
    interval_cases q <;> norm_num at h21 <;> norm_num at h02

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383352.main) := by
  intro ⟨_, h⟩
  refine one_notMem ((h 2 A0 gHom.range ⟨3, ?nil⟩ (fun h => by simpa [A0] using congrFun₂ h 2 1)
    (by ext i; fin_cases i <;> simp [A0]) ?alg (by rintro g ⟨u, rfl⟩; ext i; fin_cases i <;> simp [gHom])
    ⟨(MonoidHom.ofInjective (Units.map_injective fun u v h => by
      simpa using congrFun₂ h 2 2 : Function.Injective gHom)).symm⟩).2.1
    3 (mem (Units.mk0 6⁻¹ (by norm_num)) 3 !![0, 4, -7; 0, 2, -2; 0, 2, -2] ?six (by norm_num) 4 1 rfl
      ![0, -1, -1] _ (by decide))
    (-2) (mem 1 1 !![0, 2, -2; 0, 0, 0; 0, 1, 0] ?one one_ne_zero 1 0 rfl ![0, 0, 1] _ (by decide)))
  case nil =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A0, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]
  case alg =>
    let X : Matrix (Fin 3) (Fin 3) (MvPolynomial ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3)) ℚ) :=
      .of fun i j => .X (.inl (i, j))
    refine ⟨Set.range fun ij : Fin 3 × Fin 3 => (X - 1 - (X 2 2 - 1) • !![0, 0, 0; 0, 4, 2; 0, 2, 1] : Matrix _ _ _) ij.1 ij.2,
      fun g => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨u, rfl⟩ _ ⟨⟨i, j⟩, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [X, gHom]
    · obtain ⟨s, e⟩ : ∃ s : ℚ, g.val = 1 + s • !![0, 0, 0; 0, 4, 2; 0, 2, 1] := ⟨g.val 2 2 - 1, by
        ext i j
        have := h _ ⟨(i, j), rfl⟩
        fin_cases i <;> fin_cases j <;> simp [X] at this ⊢ <;> linarith⟩
      refine ⟨Matrix.GeneralLinearGroup.det g, Units.ext ?_⟩
      simp [gHom, e, Matrix.det_fin_three]
      ring_nf
  case six =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gHom, A0, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  case one =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A0]

end
