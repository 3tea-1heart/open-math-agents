import OMAStatements.S_mo_219106

-- Credit: @longvvy
open Matrix OMA.S_mo_219106

namespace OMA.WalshBoost

def H : Matrix (Fin 8 → Bool) (Fin 8 → Bool) ℝ :=
  of fun i j => ∏ t, if i t && j t then -1 else 1

noncomputable def e : (Fin 8 → Bool) ≃ Fin 256 := Fintype.equivFinOfCardEq (by simp)

noncomputable def W : Matrix (Fin 256) (Fin 256) ℝ := (1 / 16 : ℝ) • H.submatrix e.symm e.symm

lemma H_sq : H * H = (256 : ℝ) • 1 := by
  ext i j
  have h : (H * H) i j = ∏ t : Fin 8, ∑ b : Bool,
      (if i t && b then (-1 : ℝ) else 1) * (if b && j t then -1 else 1) := by
    simp only [H, mul_apply, of_apply, ← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun t b =>
      (if i t && b then (-1 : ℝ) else 1) * (if b && j t then -1 else 1)).symm
  have ht (t : Fin 8) :
      (∑ b : Bool, (if i t && b then (-1 : ℝ) else 1) * (if b && j t then -1 else 1)) =
        if i t = j t then 2 else 0 := by
    cases i t <;> cases j t <;> norm_num
  rw [h, Finset.prod_congr rfl fun t _ => ht t, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp; norm_num
  · simp only [hij, ↓reduceIte, mul_zero]
    have ⟨t, hne⟩ : ∃ t, i t ≠ j t := by
      by_contra h; exact hij (funext fun t => by_contra fun hn => h ⟨t, hn⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ t) (by simp [hne])

lemma W_symm : Wᵀ = W := by
  ext i j
  simp [W, H, and_comm]

lemma W_sq : W * W = 1 := by
  simp only [W, smul_mul_assoc, mul_smul_comm, smul_smul,
    submatrix_mul_equiv _ _ _ e.symm, H_sq]
  ext i j
  simp [one_apply]
  split_ifs <;> norm_num

lemma W_abs (i j : Fin 256) : |W i j| = 1 / 16 := by
  simp only [W, Matrix.smul_apply, submatrix_apply, H, of_apply, smul_eq_mul, abs_mul,
    Finset.abs_prod]
  rw [Finset.prod_eq_one fun t _ => by cases e.symm i t <;> cases e.symm j t <;> norm_num]
  norm_num

lemma sq_eq_dot (x : Fin 256 → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by
  simp [dotProduct, pow_two]

lemma W_iso (x : Fin 256 → ℝ) : (W *ᵥ x) ⬝ᵥ (W *ᵥ x) = x ⬝ᵥ x := by
  rw [← dotProduct_transpose_mulVec, W_symm, mulVec_mulVec, W_sq, one_mulVec]

lemma cross_comm (u v : Fin 256 → ℝ) : v ⬝ᵥ (W *ᵥ u) = u ⬝ᵥ (W *ᵥ v) := by
  simpa only [W_symm] using dotProduct_transpose_mulVec W v u

lemma lin_sq (a b : ℝ) (x y : Fin 256 → ℝ) :
    (a • x + b • y) ⬝ᵥ (a • x + b • y) =
      a ^ 2 * (x ⬝ᵥ x) + 2 * a * b * (x ⬝ᵥ y) + b ^ 2 * (y ⬝ᵥ y) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm y x]
  ring

lemma abs_int_le_sq (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  by_cases h : z = 0
  · simp [h]
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs h
    nlinarith [sq_abs (z : ℝ)]

lemma small_cross (x y : Fin 256 → ℤ) :
    let u : Fin 256 → ℝ := fun i => x i
    let v : Fin 256 → ℝ := fun i => y i
    |u ⬝ᵥ (W *ᵥ v)| ≤ (1 / 16 : ℝ) * (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  intro u v
  have hc (i : Fin 256) : |(W *ᵥ v) i| ≤ (1 / 16 : ℝ) * (v ⬝ᵥ v) := by
    rw [← sq_eq_dot, Finset.mul_sum]
    calc |∑ j, W i j * v j|
        ≤ ∑ j, |W i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, (1 / 16 : ℝ) * v j ^ 2 := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, W_abs]
          exact mul_le_mul_of_nonneg_left (abs_int_le_sq (y j)) (by norm_num)
  calc |u ⬝ᵥ (W *ᵥ v)|
      ≤ ∑ i, |u i * (W *ᵥ v) i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, u i ^ 2 * ((1 / 16 : ℝ) * (v ⬝ᵥ v)) :=
        Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact mul_le_mul (abs_int_le_sq (x i)) (hc i) (abs_nonneg _) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, sq_eq_dot]; ring

noncomputable def boost : Matrix (Fin 256 ⊕ Fin 256) (Fin 256 ⊕ Fin 256) ℝ :=
  fromBlocks ((5 / 4 : ℝ) • 1) ((3 / 4 : ℝ) • W) ((3 / 4 : ℝ) • W) ((5 / 4 : ℝ) • 1)

lemma boost_det : boost.det = 1 := by
  let P : Matrix (Fin 256 ⊕ Fin 256) (Fin 256 ⊕ Fin 256) ℝ :=
    fromBlocks 1 0 ((-3 / 5 : ℝ) • W) 1
  have hmul : P * boost =
      fromBlocks ((5 / 4 : ℝ) • 1) ((3 / 4 : ℝ) • W) 0 ((4 / 5 : ℝ) • 1) := by
    simp only [P, boost, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, add_zero,
      smul_mul_assoc, mul_smul_comm, Matrix.mul_one, W_sq, smul_smul, smul_zero, ← add_smul]
    norm_num
  have h := congrArg Matrix.det hmul
  simp only [det_mul, det_fromBlocks_zero₂₁, det_one, det_smul, mul_one,
    P, ← mul_pow] at h
  norm_num at h
  exact h

lemma boost_vec (z : Fin 256 ⊕ Fin 256 → ℝ) :
    boost *ᵥ z =
      Sum.elim ((5 / 4 : ℝ) • (z ∘ Sum.inl) + (3 / 4 : ℝ) • (W *ᵥ (z ∘ Sum.inr)))
        ((5 / 4 : ℝ) • (z ∘ Sum.inr) + (3 / 4 : ℝ) • (W *ᵥ (z ∘ Sum.inl))) := by
  rw [boost, fromBlocks_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, one_mulVec,
    add_comm ((3 / 4 : ℝ) • (W *ᵥ (z ∘ Sum.inl)))]

lemma boost_split (z : Fin 256 ⊕ Fin 256 → ℝ) : splitForm (boost *ᵥ z) = splitForm z := by
  simp only [splitForm, boost_vec, Sum.elim_inl, Sum.elim_inr, sq_eq_dot, lin_sq, W_iso,
    Function.comp_def]
  rw [cross_comm (fun i => z (Sum.inl i)) (fun i => z (Sum.inr i))]
  ring

lemma large_integer_null (z : Fin 256 ⊕ Fin 256 → ℤ) (hz : z ≠ 0)
    (hnull : splitForm (fun i => (z i : ℝ)) = 0) :
    4 < ∑ i, ((boost *ᵥ fun j => (z j : ℝ)) i) ^ 2 := by
  let x : Fin 256 → ℤ := z ∘ Sum.inl
  let y : Fin 256 → ℤ := z ∘ Sum.inr
  let u : Fin 256 → ℝ := fun i => x i
  let v : Fin 256 → ℝ := fun i => y i
  let m : ℤ := ∑ i, x i ^ 2
  have hmu : u ⬝ᵥ u = m := by rw [← sq_eq_dot]; push_cast [u, m]; rfl
  have hmv : v ⬝ᵥ v = m := by
    simp only [splitForm, sq_eq_dot] at hnull
    change u ⬝ᵥ u - v ⬝ᵥ v = 0 at hnull
    linarith [hnull, hmu]
  have hmpos : 0 < m := by
    by_contra! h
    have hm0 : (m : ℝ) = 0 := le_antisymm (by exact_mod_cast h) (hmu ▸ dotProduct_self_star_nonneg u)
    have hu := dotProduct_self_eq_zero.mp (hmu.trans hm0)
    have hv := dotProduct_self_eq_zero.mp (hmv.trans hm0)
    exact hz (funext fun i => by
      cases i with
      | inl i => exact Int.cast_eq_zero.mp (congrFun hu i)
      | inr i => exact Int.cast_eq_zero.mp (congrFun hv i))
  let c : ℝ := u ⬝ᵥ (W *ᵥ v)
  have htot : (∑ i, ((boost *ᵥ fun j => (z j : ℝ)) i) ^ 2) = 17 / 4 * (m : ℝ) + 15 / 4 * c := by
    rw [boost_vec, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, sq_eq_dot, lin_sq, W_iso]
    change (5 / 4 : ℝ) ^ 2 * (u ⬝ᵥ u) + 2 * (5 / 4) * (3 / 4) * (u ⬝ᵥ (W *ᵥ v)) +
        (3 / 4) ^ 2 * (v ⬝ᵥ v) +
      ((5 / 4) ^ 2 * (v ⬝ᵥ v) + 2 * (5 / 4) * (3 / 4) * (v ⬝ᵥ (W *ᵥ u)) +
        (3 / 4) ^ 2 * (u ⬝ᵥ u)) = _
    rw [cross_comm u v, hmu, hmv]
    ring
  rw [htot]
  by_cases big : 9 ≤ m
  · have hcs : 0 ≤ ((1 : ℝ) • u + (1 : ℝ) • (W *ᵥ v)) ⬝ᵥ ((1 : ℝ) • u + (1 : ℝ) • (W *ᵥ v)) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [lin_sq, W_iso, hmu, hmv] at hcs
    have hm9 : (9 : ℝ) ≤ m := by exact_mod_cast big
    linarith
  · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hmpos
    have hm8 : (m : ℝ) ≤ 8 := by exact_mod_cast (by omega : m ≤ 8)
    have hf := small_cross x y
    dsimp only at hf
    rw [hmu, hmv] at hf
    have hlow : -(1 / 16 : ℝ) * m * m ≤ c := by linarith [(abs_le.mp hf).1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hm1) (show (0 : ℝ) ≤ 256 - 15 * m by linarith)]

end OMA.WalshBoost

theorem OMA.solution : type_of% @OMA.S_mo_219106.main :=
  ⟨256, OMA.WalshBoost.boost, by decide, OMA.WalshBoost.boost_det,
    OMA.WalshBoost.boost_split, OMA.WalshBoost.large_integer_null⟩
