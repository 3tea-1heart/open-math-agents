import OMAStatements.S_oeis_a205810
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
open Polynomial Finset

namespace OMA.P_oeis_a205810

open OMA.S_oeis_a205810

lemma aeval_C_int (q : ℚ) (z : ℤ) :
    aeval q (Polynomial.C z) = (z : ℚ) := by
  simp

lemma aeval_eq_eval_map (q : ℚ) (P : Polynomial ℤ) :
    eval q (P.map (Int.castRingHom ℚ)) = aeval q P := by
  rw [eval_map, aeval_def]
  rfl

lemma chebT2_natDegree_le (n : ℕ) : (chebT2 n).natDegree ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [chebT2]
    | 1 => simp [chebT2]
    | m + 2 =>
      rw [chebT2]
      refine (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans ?_) ?_)
      · rw [natDegree_X]; have := ih (m+1) (by omega); omega
      · exact (ih m (by omega)).trans (by omega)

/-- Degree bound for `rowPolyA205810 n`: all coefficients at `k > 2 * n` vanish. -/
lemma rowPoly_coeff_eq_zero_of_gt (n k : ℕ) (hk : 2 * n < k) :
    (rowPolyA205810 n).coeff k = 0 := by
  unfold rowPolyA205810
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro j hj
  rw [mem_range] at hj
  apply coeff_eq_zero_of_natDegree_lt
  have h1 : (1 + Polynomial.X + Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans ?_) ?_) <;> simp
  refine lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add natDegree_mul_le
    (natDegree_pow_le.trans (Nat.mul_le_mul_left j h1)))) ?_
  rw [natDegree_C, natDegree_X_pow]; omega

/-- Evaluation of `chebT2 k` at `q + q⁻¹` in `ℚ` (`q ≠ 0`) equals `q^k + (q⁻¹)^k`. -/
lemma aeval_chebT2 (q : ℚ) (hq : q ≠ 0) :
    ∀ k : ℕ, aeval (q + q⁻¹) (chebT2 k) = q ^ k + (q⁻¹) ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      rw [chebT2]
      simp [show (2 : Polynomial ℤ) = (1 : Polynomial ℤ) + 1 by norm_num]
    | 1 =>
      rw [chebT2]
      simp
    | m + 2 =>
      rw [chebT2, map_sub, map_mul, aeval_X, ih (m + 1) (by omega), ih m (by omega)]
      simp only [pow_succ]
      field_simp
      ring

/-- Evaluation of `rowPolyA205810 n` at `q ≠ 0` equals `q^n * aeval (1 + q + q⁻¹) (chebT2 n)`. -/
lemma aeval_rowPoly (n : ℕ) (q : ℚ) (hq : q ≠ 0) :
    aeval q (rowPolyA205810 n) = q ^ n * aeval (1 + q + q⁻¹) (chebT2 n) := by
  have hsum : aeval (1 + q + q⁻¹) (chebT2 n) =
      ∑ j ∈ range (n + 1), ((chebT2 n).coeff j : ℚ) * (1 + q + q⁻¹) ^ j := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le (chebT2_natDegree_le n))]
    simp [Algebra.smul_def]
  rw [hsum, mul_sum]
  unfold rowPolyA205810
  rw [map_sum]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  simp only [map_mul, map_pow, map_add, map_one, aeval_C_int, aeval_X]
  have hq_eq : 1 + q + q⁻¹ = (1 + q + q ^ 2) / q := by field_simp; ring
  rw [hq_eq, div_pow]
  have hexp : q ^ n = q ^ (n - j) * q ^ j := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hexp]
  have hqj : q ^ j ≠ 0 := pow_ne_zero j hq
  field_simp

lemma poly_ext (P Q : Polynomial ℤ)
    (h : ∀ t : ℚ, ∃ x > t, aeval x P = aeval x Q) : P = Q := by
  apply Polynomial.map_injective (f := Int.castRingHom ℚ) Int.cast_injective
  apply Polynomial.eq_of_infinite_eval_eq
  intro hf
  obtain ⟨t, ht⟩ := hf.bddAbove
  obtain ⟨x, hx, e⟩ := h t
  exact hx.not_ge (ht (show eval x (P.map (Int.castRingHom ℚ)) = eval x (Q.map (Int.castRingHom ℚ)) by
    rw [aeval_eq_eval_map, aeval_eq_eval_map, e]))

/-- Palindromicity of `rowPolyA205810 n`: `a205810 n (2 * n - k) = a205810 n k` for `k ≤ 2 * n`. -/
lemma a205810_symm (n k : ℕ) (hk : k ≤ 2 * n) :
    a205810 n (2 * n - k) = a205810 n k := by
  set P : Polynomial ℤ := rowPolyA205810 n
  set Q : Polynomial ℤ :=
    ∑ j ∈ range (2 * n + 1), Polynomial.C (P.coeff (2 * n - j)) * Polynomial.X ^ j
  have hPQ : P = Q := by
    apply poly_ext
    intro t
    let m := max t 0 + 1
    have hp : 0 < m := by unfold m; positivity
    refine ⟨m,lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one,?_⟩
    have hm0 := hp.ne'
    have hP : aeval m P =
        m ^ (2 * n) * aeval (m⁻¹) P := by
      rw [aeval_rowPoly n m hm0, aeval_rowPoly n (m⁻¹) (inv_ne_zero hm0)]
      rw [inv_inv, show 1 + m⁻¹ + m = 1 + m + m⁻¹ by ring]
      rw [inv_pow, show m ^ (2 * n) = m ^ n * m ^ n by rw [← pow_add]; congr 1; omega]
      field_simp
    have hP_inv : aeval (m⁻¹) P =
        ∑ j ∈ range (2 * n + 1), (P.coeff j : ℚ) * (m⁻¹) ^ j := by
      have hdeg : P.natDegree ≤ 2 * n :=
        natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => rowPoly_coeff_eq_zero_of_gt n j hj)
      rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
      simp [Algebra.smul_def]
    rw [hP, hP_inv, mul_sum]
    simp only [Q, map_sum, map_mul, map_pow, aeval_C_int, aeval_X]
    rw [← sum_range_reflect (fun j => (P.coeff (2*n-j) : ℚ) * m^j) (2*n+1)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show 2*n+1-1-j=2*n-j by omega, show 2*n-(2*n-j)=j by omega, inv_pow,
        show m ^ (2 * n) = m ^ (2*n-j) * m^j by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
    field_simp
  have hc := congrArg (fun R => R.coeff k) hPQ
  simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_X_pow] at hc
  rw [sum_eq_single k] at hc
  · simpa [a205810, P] using hc.symm
  · intro j _ hne; simp [hne.symm]
  · intro hnot; exact absurd (mem_range.mpr (by omega)) hnot

lemma prove_main : type_of% @main := by
  intro n _
  apply poly_ext
  intro t
  let q := max t 0 + 1
  have hp : 0 < q := by unfold q; positivity
  refine ⟨q + q⁻¹,lt_add_of_lt_of_nonneg (lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one) (by positivity),?_⟩
  have hq := hp.ne'
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq
  have hL : aeval (q + q⁻¹) ((chebT2 n).comp (Polynomial.X + 1)) =
      (q ^ n)⁻¹ * aeval q (rowPolyA205810 n) := by
    rw [aeval_comp, map_add, aeval_X, map_one,
        show q + q⁻¹ + 1 = 1 + q + q⁻¹ by ring, aeval_rowPoly n q hq]
    field_simp
  have hRpoly : aeval q (rowPolyA205810 n) =
      ∑ j ∈ range (2 * n + 1), (a205810 n j : ℚ) * q ^ j := by
    have hdeg : (rowPolyA205810 n).natDegree ≤ 2 * n :=
      natDegree_le_iff_coeff_eq_zero.mpr (fun j hj => rowPoly_coeff_eq_zero_of_gt n j hj)
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
    simp [a205810, Algebra.smul_def]
  rw [hL,hRpoly,map_sub,map_sum,aeval_C_int]
  simp only [map_mul, aeval_C_int, aeval_chebT2 q hq]
  rw [show 2 * n + 1 = n + (n + 1) by omega, sum_range_add,
      ← sum_range_reflect (fun j => (a205810 n j : ℚ) * q ^ j) n]
  simp only [sum_range_succ',Nat.add_zero,Nat.sub_zero,pow_zero,mul_add,mul_sum]
  have hc : (q ^ n)⁻¹ * ((a205810 n n : ℚ) * q ^ n) = (a205810 n n : ℚ) := by field_simp
  rw [hc, ← add_assoc, ← sum_add_distrib]
  have hpair (k : ℕ) (hk : k ∈ range n) :
      (q ^ n)⁻¹ * ((a205810 n (n - 1 - k) : ℚ) * q ^ (n - 1 - k)) +
      (q ^ n)⁻¹ * ((a205810 n (n + (k+1)) : ℚ) * q ^ (n + (k+1))) =
      (a205810 n (n - (k+1)) : ℚ) * (q ^ (k+1) + (q⁻¹) ^ (k+1)) := by
    rw [mem_range] at hk
    have e := a205810_symm n (n - (k+1)) (by omega)
    rw [show 2*n-(n-(k+1))=n+(k+1) by omega] at e
    rw [e,show n-1-k=n-(k+1) by omega,pow_add q n,inv_pow,
        show q ^ n = q ^ (n-(k+1)) * q ^ (k+1) by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
    field_simp
    ring
  rw [sum_congr rfl hpair]
  simp only [mul_add]
  ring

end OMA.P_oeis_a205810

theorem OMA.solution : type_of% @OMA.S_oeis_a205810.main :=
  OMA.P_oeis_a205810.prove_main
