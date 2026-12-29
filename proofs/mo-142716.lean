import OMAStatements.S_mo_142716

namespace OMA.S_mo_142716

variable {n : ℕ} {K : Type} [Field K]

-- 每个矩阵单位都是特征向量，特征值为相应行、列的对角元之比。
private theorem ad_diagonal (b : Fin n → ℕ) (t : Fin n → Kˣ) :
    parabolicAd b t =
      Matrix.diagonal (fun p : Entries b => ((t p.val.1 / t p.val.2 : Kˣ) : K)) := by
  ext p q
  simp only [parabolicAd, Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : p = q
  · subst q
    simp [div_eq_mul_inv]
  · have hne : ¬ (q.val.1 = p.val.1 ∧ q.val.2 = p.val.2) :=
      fun he => h (Subtype.ext (Prod.ext he.1 he.2)).symm
    rw [Matrix.single_apply_of_ne _ _ _ _ _ hne, Matrix.diagonal_apply_ne _ h,
      mul_zero, zero_mul]

-- 分子按行、分母按列重排，得到各坐标的整数指数。
private theorem det_ad (b : Fin n → ℕ) (t : Fin n → Kˣ) :
    (parabolicAd b t).det = ((∏ i, t i ^ twiceRho b i : Kˣ) : K) := by
  rw [ad_diagonal, Matrix.det_diagonal, ← Units.coe_prod]
  apply congrArg (fun u : Kˣ => (u : K))
  rw [← Finset.prod_subtype (p := fun p : Fin n × Fin n => b p.1 ≤ b p.2)
    (Finset.univ.filter fun p : Fin n × Fin n => b p.1 ≤ b p.2)
    (by simp) (fun p => t p.1 / t p.2)]
  rw [Finset.prod_div_distrib, Finset.prod_filter, Fintype.prod_prod_type,
    Finset.prod_filter, Fintype.prod_prod_type_right]
  simp only [← Finset.prod_filter, Finset.prod_const, twiceRho,
    zpow_natCast_sub_natCast, Finset.prod_div_distrib]

private theorem exponent_unique [CharZero K] {a c : ℤ}
    (h : ∀ z : Kˣ, ((z ^ a : Kˣ) : K) = ((z ^ c : Kˣ) : K)) : a = c := by
  have he : (2 : K) ^ a = (2 : K) ^ c := by
    have h₂ := h (Units.mk0 (2 : K) (by norm_num))
    rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at h₂
    exact h₂
  apply (zpow_right_inj₀ (a := (2 : ℚ)) (by norm_num) (by norm_num)).mp
  apply Rat.cast_injective (α := K)
  simpa only [Rat.cast_zpow, Rat.cast_ofNat] using he

private theorem weight_unique [CharZero K] (b : Fin n → ℕ) (w : Fin n → ℤ)
    (h : ∀ t : Fin n → Kˣ, (parabolicAd b t).det = ((∏ i, t i ^ w i : Kˣ) : K)) :
    w = twiceRho b := by
  funext i
  apply exponent_unique (K := K)
  intro z
  let t : Fin n → Kˣ := fun j => if j = i then z else 1
  have ht (v : Fin n → ℤ) : (∏ j, t j ^ v j) = z ^ v i := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [t]
    · intro j _ hji
      simp [t, hji]
  rw [← ht w, ← ht (twiceRho b), ← h, det_ad]

private theorem prod_powers (z : Kˣ) (f : Fin n → ℤ) :
    (∏ i, z ^ f i) = z ^ (∑ i, f i) := by
  suffices ∀ u : Finset (Fin n), (∏ i ∈ u, z ^ f i) = z ^ (∑ i ∈ u, f i) from
    this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simp
  | @insert i u hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

private theorem det_cocharacter (b : Fin n → ℕ) (v : Fin n → ℤ) (z : Kˣ) :
    (parabolicAd b (fun i => z ^ v i)).det =
      ((z ^ (∑ i, v i * twiceRho b i) : Kˣ) : K) := by
  rw [det_ad, ← prod_powers]
  simp only [zpow_mul]

-- 比较两个块编号。对第二个变量求和即得行、列计数之差。
private def cmpBlock (a c : ℕ) : ℤ :=
  (if a ≤ c then 1 else 0) - (if c ≤ a then 1 else 0)

-- 三个编号不全相等时，三个顶点的贡献之和为 1，包括恰有两个相等的情形。
private theorem three_blocks (a c d : ℕ) :
    cmpBlock a c * cmpBlock a d + cmpBlock c a * cmpBlock c d +
      cmpBlock d a * cmpBlock d c =
    1 - (if a = c then (1 : ℤ) else 0) * (if a = d then (1 : ℤ) else 0) := by
  unfold cmpBlock
  split_ifs <;> omega

private theorem sum_products (f : Fin n → Fin n → ℤ) :
    (∑ i, ∑ j, ∑ k, f i j * f i k) = ∑ i, (∑ j, f i j) ^ 2 := by
  simp only [sq, ← Finset.mul_sum, ← Finset.sum_mul]

private theorem rho_norm (b : Fin n → ℕ) :
    (∑ i, twiceRho b i ^ 2) =
      ((n : ℤ) ^ 3 - ∑ i, blockSize b i ^ 2) / 3 := by
  let f := fun i j => cmpBlock (b i) (b j)
  let e := fun i j => if b i = b j then (1 : ℤ) else 0
  have hf (i) : (∑ j, f i j) = twiceRho b i := by
    simp only [f, cmpBlock, Finset.sum_sub_distrib, Finset.sum_boole, twiceRho]
  have he (i) : (∑ j, e i j) = blockSize b i := by
    simp only [e, Finset.sum_boole, blockSize]
  have h₂ : (∑ i, ∑ j, ∑ k, f j i * f j k) =
      ∑ i, ∑ j, ∑ k, f i j * f i k := Finset.sum_comm
  have h₃ : (∑ i, ∑ j, ∑ k, f k i * f k j) =
      ∑ i, ∑ j, ∑ k, f i j * f i k := by
    calc
      _ = ∑ i, ∑ k, ∑ j, f k i * f k j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have h : (∑ i, ∑ j, ∑ k, (f i j * f i k + f j i * f j k + f k i * f k j)) =
      ∑ i, ∑ j, ∑ k, (1 - e i j * e i k) := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => three_blocks (b i) (b j) (b k)
  have hc : (∑ _i : Fin n, ∑ _j : Fin n, ∑ _k : Fin n, (1 : ℤ)) = (n : ℤ) ^ 3 := by
    simp [pow_succ, mul_assoc]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, h₂, h₃, hc,
    sum_products, hf, he] at h
  omega

private theorem shift_formula (b : Fin n → ℕ) (g : ℕ) (μ : Fin n → ℤ) :
    (∑ i, (((g : ℤ) - 1) * twiceRho b i - μ i) * twiceRho b i) =
      ((g : ℤ) - 1) * (((n : ℤ) ^ 3 - ∑ i, blockSize b i ^ 2) / 3) -
        ∑ i, twiceRho b i * μ i := by
  rw [← rho_norm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

end OMA.S_mo_142716

open OMA.S_mo_142716

theorem OMA.solution : type_of% @OMA.S_mo_142716.main := by
  intro K _ _ n b g μ w s
  constructor
  · rintro ⟨hw, hs⟩
    have h := weight_unique b w hw
    subst w
    refine ⟨rfl, exponent_unique (K := K) ?_⟩
    intro z
    rw [← hs, det_cocharacter, shift_formula]
  · rintro ⟨rfl, rfl⟩
    refine ⟨det_ad b, ?_⟩
    intro z
    rw [det_cocharacter, shift_formula]
