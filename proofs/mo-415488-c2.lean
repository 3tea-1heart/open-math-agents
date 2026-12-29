import OMAStatements.S_mo_415488_c2

namespace OMA.P_mo_415488_c2
open OMA.S_mo_415488_c2 Filter Asymptotics
open scoped Matrix.Norms.Frobenius

lemma fro_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    ‖M‖ = √(∑ i, ∑ j, ‖M i j‖ ^ 2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  norm_cast

def sg (n k : ℕ) (i : Fin n) : ℂ := if (i : ℕ) < 2 * k ∧ (i : ℕ) % 2 = 1 then -1 else 1

def sw (n k : ℕ) (h : 2 * k ≤ n) (i : Fin n) : Fin n :=
  if h1 : (i : ℕ) < 2 * k then
    (if h2 : (i : ℕ) % 2 = 1 then ⟨i - 1, by omega⟩ else ⟨i + 1, by omega⟩) else i

lemma sw_val (n k : ℕ) (h : 2 * k ≤ n) (i : Fin n) : (sw n k h i : ℕ) =
    if (i : ℕ) < 2 * k then (if (i : ℕ) % 2 = 1 then (i : ℕ) - 1 else i + 1) else i := by
  unfold sw; split_ifs <;> rfl

lemma sw_sw (n k : ℕ) (h : 2 * k ≤ n) (i : Fin n) : sw n k h (sw n k h i) = i := by
  apply Fin.ext
  rw [sw_val, sw_val]
  split_ifs <;> omega

lemma eq_sw (n k : ℕ) (h : 2 * k ≤ n) (i j : Fin n) : i = sw n k h j ↔ j = sw n k h i := by
  constructor <;> (rintro rfl; rw [sw_sw])

noncomputable def matB (n k : ℕ) (h : 2 * k ≤ n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if j = sw n k h i then 1 else 0

lemma A_mem (n k : ℕ) : Matrix.diagonal (sg n k) ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  simp only [sg, Pi.star_apply]
  split_ifs <;> simp

lemma B_mem (n k : ℕ) (h : 2 * k ≤ n) : matB n k h ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext i j
  have hinj : (sw n k h i = sw n k h j) ↔ i = j := by
    constructor
    · intro e; rw [← sw_sw n k h i, e, sw_sw]
    · rintro rfl; rfl
  simp [Matrix.mul_apply, matB, Matrix.one_apply, hinj, eq_comm]

lemma sum_lt (n k : ℕ) (h : 2 * k ≤ n) (a b : ℝ) :
    ∑ i : Fin n, (if (i : ℕ) < 2 * k then (if (i : ℕ) % 2 = 1 then a else b) else 0)
      = k * (a + b) := by
  rw [Fin.sum_univ_eq_sum_range
    (fun i : ℕ => if i < 2 * k then (if i % 2 = 1 then a else b) else 0) n]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range m, (if 2 * k + x < 2 * k then
      (if (2 * k + x) % 2 = 1 then a else b) else 0) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [if_neg (by omega)]
  rw [h2, add_zero, Finset.sum_congr rfl
    (fun x hx => if_pos (Finset.mem_range.1 hx))]
  clear h2 h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      if_neg (by omega), if_pos (by omega)]
    push_cast; ring

lemma normA (n k : ℕ) (h : 2 * k ≤ n) : ‖Matrix.diagonal (sg n k) - 1‖ = √(4 * k) := by
  rw [fro_eq]
  congr 1
  have : ∀ i : Fin n, ∑ j, ‖(Matrix.diagonal (sg n k) - 1) i j‖ ^ 2
      = if (i : ℕ) < 2 * k then (if (i : ℕ) % 2 = 1 then 4 else 0) else 0 := by
    intro i
    rw [Finset.sum_eq_single i]
    · simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, sg]
      split_ifs <;> first | omega | norm_num
    · intro j _ hj
      simp [Matrix.sub_apply, Matrix.diagonal_apply_ne' _ hj, Matrix.one_apply_ne' hj]
    · simp
  rw [Finset.sum_congr rfl fun i _ => this i, sum_lt n k h]
  ring

lemma sw_ne (n k : ℕ) (h : 2 * k ≤ n) (i : Fin n) (hi : (i : ℕ) < 2 * k) : sw n k h i ≠ i := by
  intro e
  have := congrArg Fin.val e
  rw [sw_val] at this
  split_ifs at this <;> omega

lemma normB (n k : ℕ) (h : 2 * k ≤ n) : ‖matB n k h - 1‖ = √(4 * k) := by
  rw [fro_eq]
  congr 1
  have : ∀ i : Fin n, ∑ j, ‖(matB n k h - 1) i j‖ ^ 2
      = if (i : ℕ) < 2 * k then (if (i : ℕ) % 2 = 1 then 2 else 2) else 0 := by
    intro i
    by_cases hi : (i : ℕ) < 2 * k
    · have hne := sw_ne n k h i hi
      have e : ∀ j, ‖(matB n k h - 1) i j‖ ^ 2
          = (if j = sw n k h i then (1 : ℝ) else 0) + (if j = i then 1 else 0) := by
        intro j
        simp only [Matrix.sub_apply, matB, Matrix.of_apply, Matrix.one_apply]
        by_cases h1 : j = sw n k h i
        · have : i ≠ j := by rw [h1]; exact hne.symm
          simp [h1, hne, hne.symm]
        · by_cases h2 : j = i
          · subst h2; simp [h1]
          · simp [h1, h2, Ne.symm h2]
      rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib]
      simp [hi]; norm_num
    · have : sw n k h i = i := by apply Fin.ext; rw [sw_val, if_neg hi]
      rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j _
      simp [matB, this, Matrix.one_apply, eq_comm]
  rw [Finset.sum_congr rfl fun i _ => this i, sum_lt n k h]
  ring

lemma normC (n k : ℕ) (h : 2 * k ≤ n) :
    ‖Matrix.diagonal (sg n k) * matB n k h - matB n k h * Matrix.diagonal (sg n k)‖
      = √(8 * k) := by
  rw [fro_eq]
  congr 1
  have : ∀ i : Fin n, ∑ j, ‖(Matrix.diagonal (sg n k) * matB n k h
      - matB n k h * Matrix.diagonal (sg n k)) i j‖ ^ 2
      = if (i : ℕ) < 2 * k then (if (i : ℕ) % 2 = 1 then 4 else 4) else 0 := by
    intro i
    rw [Finset.sum_eq_single (sw n k h i)]
    · simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, matB, Matrix.of_apply,
        sg, sw_val]
      split_ifs <;> first | omega | norm_num
    · intro j _ hj
      simp [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, matB, hj]
    · simp
  rw [Finset.sum_congr rfl fun i _ => this i, sum_lt n k h]
  ring

lemma second (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
    (ho : r =o[atTop] (fun n : ℕ => √(n : ℝ))) :
      ∃ A B : (n : ℕ) → Matrix.unitaryGroup (Fin n) ℂ,
        (fun n => dist1 (A n)) =Θ[atTop] r ∧
        (fun n => dist1 (B n)) =Θ[atTop] r ∧
        ∀ n, comm (A n) (B n) = √2 * dist1 (A n) ∧ comm (A n) (B n) = √2 * dist1 (B n) := by
  let k : ℕ → ℕ := fun n => min ⌊r n ^ 2⌋₊ (n / 2)
  have hk : ∀ n, 2 * k n ≤ n := fun n => by
    have : k n ≤ n / 2 := min_le_right _ _
    omega
  have hT : (fun n => √(4 * (k n : ℝ))) =Θ[atTop] r := by
    have h1 := ho.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    have h2 := hr.eventually_ge_atTop 2
    have key : ∀ᶠ n in atTop, r n ≤ √(4 * (k n : ℝ)) ∧ √(4 * (k n : ℝ)) ≤ 2 * r n ∧ 2 ≤ r n := by
      filter_upwards [h1, h2] with n h1 h2
      have h0 : 0 ≤ r n := by linarith
      rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
      have hs : r n ^ 2 ≤ n / 4 := by
        have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
      have hf : ⌊r n ^ 2⌋₊ ≤ n / 2 := by
        have a := Nat.floor_le (sq_nonneg (r n))
        have : 4 * ⌊r n ^ 2⌋₊ ≤ n := by
          have : (4 : ℝ) * (⌊r n ^ 2⌋₊ : ℝ) ≤ n := by linarith
          exact_mod_cast this
        omega
      have hkn : k n = ⌊r n ^ 2⌋₊ := min_eq_left hf
      rw [hkn]
      have a := Nat.floor_le (sq_nonneg (r n))
      have b := Nat.lt_floor_add_one (r n ^ 2)
      refine ⟨Real.le_sqrt_of_sq_le (by nlinarith), ?_, h2⟩
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    constructor
    · apply IsBigO.of_bound 2
      filter_upwards [key] with n h
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by linarith [h.2.2])]
      exact h.2.1
    · apply IsBigO.of_bound 1
      filter_upwards [key] with n h
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by linarith [h.2.2])]
      linarith [h.1]
  have hs : ∀ n, √(8 * (k n : ℝ)) = √2 * √(4 * (k n : ℝ)) := fun n => by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  refine ⟨fun n => ⟨_, A_mem n (k n)⟩, fun n => ⟨_, B_mem n (k n) (hk n)⟩, ?_, ?_, fun n => ?_⟩
  · simpa only [dist1, normA _ _ (hk _)] using hT
  · simpa only [dist1, normB _ _ (hk _)] using hT
  · simp only [dist1, OMA.S_mo_415488_c2.comm, normA _ _ (hk _), normB _ _ (hk _), normC _ _ (hk _), hs, and_self]

lemma first : ¬ CommutatorShrinks := by
  intro H
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n : ℕ => √√(n : ℝ)) atTop atTop := Real.tendsto_sqrt_atTop.comp hsq
  have ho : (fun n : ℕ => √√(n : ℝ)) =o[atTop] (fun n : ℕ => √(n : ℝ)) := by
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [hr.eventually_ge_atTop (1 / c)] with n hn
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := Real.mul_self_sqrt (Real.sqrt_nonneg (n : ℝ))
    have h2 : 1 ≤ c * √√(n : ℝ) := by
      rw [div_le_iff₀ hc] at hn; linarith
    nlinarith [Real.sqrt_nonneg √(n : ℝ)]
  obtain ⟨A, B, hA, hB, hC⟩ := second _ hr ho
  have h := (H A B (hA.1.trans_isLittleO ho) (hB.1.trans_isLittleO ho)).1
  have h3 : (fun n => dist1 (A n)) =o[atTop] (fun n => dist1 (A n)) := by
    refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun n => ?_)) h
    have h0 : 0 ≤ dist1 (A n) := norm_nonneg _
    have : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
    rw [(hC n).1, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
    nlinarith
  have h4 := (hA.2.trans_isLittleO h3).trans_isBigO hA.1
  have h5 := h4.bound (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨n, h5, h6⟩ := (h5.and (hr.eventually_ge_atTop 1)).exists
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h5
  linarith

end OMA.P_mo_415488_c2

theorem OMA.solution : type_of% @OMA.S_mo_415488_c2.main :=
  ⟨OMA.P_mo_415488_c2.first, OMA.P_mo_415488_c2.second⟩
