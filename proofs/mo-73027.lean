import OMAStatements.S_mo_73027
import Mathlib

namespace OMA.P_mo_73027

open Matrix Real

private lemma bnd {α x N : ℝ} (hα : α * N = 2 * π) (h1 : 1 ≤ |x|) (h2 : |x| ≤ N - 1) :
    cos (α * x) ≤ cos α := by
  have h0 : 0 < α := pos_of_mul_pos_left (hα ▸ two_pi_pos) (by linarith)
  have h3 := le_mul_of_one_le_right h0.le h1
  have h4 := mul_le_mul_of_nonneg_left h2 h0.le
  rw [← cos_abs, abs_mul, abs_of_pos h0]
  rcases le_total (α * |x|) π with h | h
  · exact cos_le_cos_of_nonneg_of_le_pi h0.le h h3
  · rw [← cos_two_pi_sub (α * |x|)]
    exact cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) (by linarith)

private lemma arc {α : ℝ} {n a b : ℕ} (hα : α * n = 2 * π) (ha : a < n) (hb : b < n) (h : a ≠ b) :
    cos (α * a) * cos (α * b) + sin (α * a) * sin (α * b) ≤ cos α := by
  have h1 : (1 : ℤ) ≤ |(a : ℤ) - b| := Int.one_le_abs (by omega)
  have ha' : (a : ℝ) + 1 ≤ n := by exact_mod_cast ha
  have hb' : (b : ℝ) + 1 ≤ n := by exact_mod_cast hb
  rw [← cos_sub, ← mul_sub]
  exact bnd hα (by exact_mod_cast h1) (abs_sub_le_of_nonneg_of_le a.cast_nonneg (by linarith)
    b.cast_nonneg (by linarith))

private lemma crs {α : ℝ} {n j : ℕ} (k : ℝ) (hα : α * n = 2 * π) (h1 : 1 ≤ j) (h2 : j < n)
    (h : 2 * j + 2 ≤ n ∨ n + 2 ≤ 2 * j) : cos k * cos (α * j) ≤ cos α := by
  have h1' : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have h2' : (j : ℝ) + 1 ≤ n := by exact_mod_cast h2
  have h' : 2 * (j : ℝ) + 2 ≤ n ∨ (n : ℝ) + 2 ≤ 2 * j := by exact_mod_cast h
  have a := bnd hα (x := j) (by rwa [Nat.abs_cast]) (by rw [Nat.abs_cast]; linarith)
  have b := bnd hα (x := j - n / 2) (le_abs'.2 (h'.imp (fun _ => by linarith) fun _ => by linarith))
    (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [mul_sub, show α * (n / 2) = π by linear_combination hα / 2, cos_sub_pi] at b
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (abs_le.2 ⟨by linarith, a⟩)

private def J (n i : ℕ) : ℕ := if 2 * i + 4 ≤ n then i + 1 else i + 2 + n % 2

private noncomputable def c (n : ℕ) (α : ℝ) : Fin n ⊕ Fin (n - 2 - n % 2) → Fin 3 → ℝ :=
  Sum.elim (fun a => ![cos (α * a), sin (α * a), 0])
    fun a => ![cos (α * J n a), 0, sin (α * J n a)]

private lemma c_unit (n : ℕ) (α : ℝ) (x) : c n α x ⬝ᵥ c n α x = 1 := by
  rcases x with a | a <;> simp [c, ← sq]

private lemma c_le {α : ℝ} {n : ℕ} (hα : α * n = 2 * π) (x y) (h : x ≠ y) :
    c n α x ⬝ᵥ c n α y ≤ cos α := by
  have hJ : ∀ a : Fin (n - 2 - n % 2), 1 ≤ J n a ∧ J n a < n ∧
      (2 * J n a + 2 ≤ n ∨ n + 2 ≤ 2 * J n a) := fun a => by
    have := a.2
    unfold J
    split_ifs <;> omega
  rcases x with a | a <;> rcases y with b | b <;> simp [c]
  · exact arc hα a.2 b.2 (by simpa [Fin.ext_iff] using h)
  · exact crs _ hα (hJ b).1 (hJ b).2.1 (hJ b).2.2
  · rw [mul_comm]
    exact crs _ hα (hJ a).1 (hJ a).2.1 (hJ a).2.2
  · refine arc hα (hJ a).2.1 (hJ b).2.1 fun e => h ?_
    unfold J at e
    congr 1
    ext
    split_ifs at e <;> omega

private lemma rot (u w : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hw : w ⬝ᵥ w = 1) :
    ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R *ᵥ u = w := by
  obtain ⟨a, ha, h⟩ : ∃ a : Fin 3 → ℝ, a ⬝ᵥ a ≠ 0 ∧ (2 / (a ⬝ᵥ a) * (a ⬝ᵥ u)) • a = u + w := by
    by_cases h0 : u + w = 0
    · obtain ⟨a, ha, h⟩ := exists_mulVec_eq_zero_iff.2
        (det_eq_zero_of_row_eq_zero (A := of ![u, 0, 0]) 1 fun _ => rfl)
      refine ⟨a, dotProduct_self_eq_zero.not.2 ha, ?_⟩
      rw [dotProduct_comm a u, show u ⬝ᵥ a = 0 from congrFun h 0, h0, mul_zero, zero_smul]
    · have ha := dotProduct_self_eq_zero.not.2 h0
      refine ⟨_, ha, ?_⟩
      have e : (u + w) ⬝ᵥ (u + w) = 2 * ((u + w) ⬝ᵥ u) := by
        simp only [add_dotProduct, dotProduct_add, hu, hw, dotProduct_comm w u]
        ring
      rw [div_mul_eq_mul_div, ← e, div_self ha, one_smul]
  refine ⟨(2 / (a ⬝ᵥ a)) • vecMulVec a a - 1,
    mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩, ?_⟩
  · rw [transpose_sub, transpose_smul, transpose_vecMulVec, transpose_one]
    simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, vecMulVec_mul_vecMulVec,
      vecMulVec_smul, smul_smul, mul_one, one_mul, div_mul_cancel₀ _ ha]
    module
  · have hs := vec3_dotProduct a a
    generalize a ⬝ᵥ a = s at hs ha ⊢
    simp [det_fin_three, vecMulVec_apply, one_apply]
    field_simp
    rw [hs]
    ring
  · rw [sub_mulVec, smul_mulVec, vecMulVec_mulVec, one_mulVec, op_smul_eq_smul, smul_smul, h,
      add_sub_cancel_left]

private lemma cap (u v p : Fin 3 → ℝ) (D : ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hp : p ⬝ᵥ p = 1) (huv : u ⬝ᵥ v ≤ cos D) (hc : 0 ≤ cos (D / 2))
    (hup : cos (D / 2) < u ⬝ᵥ p) (hvp : cos (D / 2) < v ⬝ᵥ p) : False := by
  have h : ((u + v) ⬝ᵥ p) ^ 2 ≤ (u + v) ⬝ᵥ (u + v) * (p ⬝ᵥ p) := by
    simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (u + v) p
  have e := cos_two_mul (D / 2)
  rw [mul_div_cancel₀ D two_ne_zero] at e
  simp only [hp, add_dotProduct, dotProduct_add, hu, hv, dotProduct_comm v u] at h
  have := pow_lt_pow_left₀ (add_lt_add hup hvp) (by linarith) two_ne_zero
  linarith

end OMA.P_mo_73027

open OMA.P_mo_73027 Matrix Real in
theorem OMA.solution : type_of% @OMA.S_mo_73027.main := by
  intro n hn D hD0 hDn C hC ⟨v, hv, hcap⟩
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hα : 2 * π / n * n = 2 * π := div_mul_cancel₀ _ (by positivity)
  have hαπ : 2 * π / n ≤ π := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_pos]
  have hcos := cos_le_cos_of_nonneg_of_le_pi hD0.le hαπ hDn
  have hcos1 : cos (2 * π / n) < 1 :=
    cos_zero ▸ cos_lt_cos_of_nonneg_of_le_pi le_rfl hαπ (by positivity)
  let e := (finCongr (show (if Even n then 2 * n - 2 else 2 * n - 3) = n + (n - 2 - n % 2) by
    simp only [Nat.even_iff]
    split_ifs <;> omega)).trans finSumFinEquiv.symm
  choose R hR hRv using fun i => rot v _ hv (c_unit n (2 * π / n) (e i))
  have key := fun i j h => c_le hα (e i) (e j) (e.injective.ne h)
  refine ⟨R, fun i j hij => ?_, hR, fun i j h => ?_⟩
  · by_contra h
    have := key i j h
    rw [← hRv i, hij, hRv, c_unit] at this
    linarith
  · rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hE⟩
    have iso : ∀ k x y, (R k *ᵥ x) ⬝ᵥ (R k *ᵥ y) = x ⬝ᵥ y := fun k x y => by
      rw [dotProduct_mulVec, vecMul_mulVec, (mem_orthogonalGroup_iff' _ _).1 (hR k).1, vecMul_one]
    exact cap _ _ (R i *ᵥ p) D (c_unit _ _ (e i)) (c_unit _ _ (e j)) ((iso i p p).trans (hC p hp))
      ((key i j h).trans hcos) (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], by linarith⟩)
      (by rw [← hRv i, iso]; exact hcap p hp) (by rw [← hE, ← hRv j, iso]; exact hcap q hq)
