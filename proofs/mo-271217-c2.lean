import OMAStatements.S_mo_271217_c2

namespace OMA.P_mo_271217_c2
open OMA.S_mo_271217_c2 Polynomial

lemma sum_odd {K : Type*} [Field K] (c : ℕ → K) (x : K) (n : ℕ) :
    ∑ m ∈ Finset.range (2 * n + 1), c m * x ^ m - ∑ m ∈ Finset.range (2 * n + 1), c m * (-x) ^ m
      = x * ∑ l ∈ Finset.range n, (x ^ 2) ^ l * (2 * c (2 * l + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ (fun m => c m * (-x) ^ m),
      Finset.sum_range_succ (fun m => c m * (-x) ^ m), Finset.sum_range_succ _ n, mul_add, ← ih]
    have h1 : (-x) ^ (2 * n + 1) = -x ^ (2 * n + 1) := Odd.neg_pow ⟨n, rfl⟩ x
    have h2 : (-x) ^ (2 * n + 1 + 1) = x ^ (2 * n + 1 + 1) := Even.neg_pow ⟨n + 1, by ring⟩ x
    rw [h1, h2, ← pow_mul]
    ring

lemma natDeg (k : ℕ) : (descPochhammer ℤ k).natDegree = k := descPochhammer_natDegree ℤ k

lemma coeff_top (k : ℕ) : (descPochhammer ℤ k).coeff k = 1 := by
  have h := monic_descPochhammer ℤ k
  rw [Monic, leadingCoeff, natDeg] at h
  exact h

lemma coeff_next (m : ℕ) : 2 * (descPochhammer ℤ (m + 1)).coeff m = -(((m : ℤ) + 1) * m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, mul_sub, coeff_sub, coeff_mul_X]
    have : ((m + 1 : ℕ) : ℤ[X]) = C ((m + 1 : ℕ) : ℤ) := by simp
    rw [this, coeff_mul_C, coeff_top, mul_sub, ih]
    push_cast
    ring

lemma entry {K : Type*} [Field K] (x : K) (hx : x ≠ 0) (n k : ℕ) (hk : k ≤ 2 * n) :
    (falling x k - falling (-x) k) / x =
      ∑ l : Fin n, (x ^ 2) ^ (l : ℕ) *
        ((2 * (descPochhammer ℤ k).coeff (2 * (l : ℕ) + 1) : ℤ) : K) := by
  have hd : (descPochhammer K k).natDegree < 2 * n + 1 := by
    rw [← descPochhammer_map (Int.castRingHom K) k]
    have := natDegree_map_le (f := Int.castRingHom K) (p := descPochhammer ℤ k)
    rw [natDeg] at this
    omega
  have hc : ∀ m, (descPochhammer K k).coeff m = ((descPochhammer ℤ k).coeff m : K) := by
    intro m
    rw [← descPochhammer_map (Int.castRingHom K) k, coeff_map]
    simp
  unfold falling
  rw [eval_eq_sum_range' hd, eval_eq_sum_range' hd, sum_odd, mul_div_cancel_left₀ _ hx,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hc]
  push_cast
  rfl

lemma prod_fact {K : Type*} [Field K] (n : ℕ) :
    ∏ j : Fin n, ((-((2 * ((j : ℕ) : ℤ) + 2) * (2 * ((j : ℕ) : ℤ) + 1)) : ℤ) : K)
      = (-1) ^ n * ((2 * n).factorial : K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring

lemma det_aux {K : Type*} [Field K] {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (hT : ∀ l j : Fin n, j < l → T l j = 0) (v : Fin n → K) :
    (Matrix.vandermonde v * T.map (Int.cast : ℤ → K)).det =
      (∏ j, (T j j : K)) * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (v j - v i) := by
  rw [Matrix.det_mul, Matrix.det_vandermonde, mul_comm, Matrix.det_of_isUpperTriangular]
  · simp
  · intro l j h
    have h' : j < l := h
    simp [hT l j h']

end OMA.P_mo_271217_c2

open OMA.S_mo_271217_c2 OMA.P_mo_271217_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_271217_c2.main := by
  intro n
  let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun l j =>
    2 * (descPochhammer ℤ (2 * (j : ℕ) + 1)).coeff (2 * (l : ℕ) + 1)
  let B : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun l j =>
    2 * (descPochhammer ℤ (2 * (j : ℕ) + 2)).coeff (2 * (l : ℕ) + 1)
  have hA : ∀ l j : Fin n, j < l → A l j = 0 := by
    intro l j h
    have h' : (j : ℕ) < l := h
    simp only [A, Matrix.of_apply]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDeg]; omega), mul_zero]
  have hB : ∀ l j : Fin n, j < l → B l j = 0 := by
    intro l j h
    have h' : (j : ℕ) < l := h
    simp only [B, Matrix.of_apply]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [natDeg]; omega), mul_zero]
  have dA : ∀ j : Fin n, A j j = 2 := by
    intro j
    simp only [A, Matrix.of_apply]
    rw [coeff_top, mul_one]
  have dB : ∀ j : Fin n, B j j = -((2 * ((j : ℕ) : ℤ) + 2) * (2 * ((j : ℕ) : ℤ) + 1)) := by
    intro j
    simp only [B, Matrix.of_apply]
    rw [coeff_next]
    push_cast
    ring
  refine ⟨A, B, fun l j h => ⟨hA l j h, hB l j h⟩, fun j => ⟨dA j, dB j⟩, ?_⟩
  intro K _ x hx
  have e1 : oddMatrix x = Matrix.vandermonde (fun i => x i ^ 2) * A.map (Int.cast : ℤ → K) := by
    ext i j
    rw [Matrix.mul_apply]
    exact entry (x i) (hx i) n _ (by omega)
  have e2 : evenMatrix x = Matrix.vandermonde (fun i => x i ^ 2) * B.map (Int.cast : ℤ → K) := by
    ext i j
    rw [Matrix.mul_apply]
    exact entry (x i) (hx i) n _ (by omega)
  refine ⟨e1, e2, ?_, ?_⟩
  · rw [e1, det_aux A hA]
    simp [dA]
  · rw [e2, det_aux B hB]
    simp only [dB]
    rw [prod_fact]
