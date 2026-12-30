import OMAStatements.S_oeis_a266873

namespace OMA.P_oeis_a266873

open OMA.S_oeis_a266873 PowerSeries

def live (t : ℕ) (i : ℤ) : Prop :=
  (-(t : ℤ) ≤ i ∧ i ≤ t ∧ i % 2 = 0) ∨ (t % 2 = 1 ∧ (i < -(t : ℤ) ∨ (t : ℤ) < i))

lemma table (l c r : Bool) :
    eca 77 l c r = true ↔ (c = true ∧ r = false) ∨ (l = false ∧ r = false) ∨ (l = false ∧ c = true) := by
  cases l <;> cases c <;> cases r <;> decide

set_option maxHeartbeats 2000000 in
lemma state_iff (t : ℕ) (i : ℤ) : state t i = true ↔ live t i := by
  induction t generalizing i with
  | zero => simp [state, live]; omega
  | succ t ih =>
    rw [state, table]
    simp only [Bool.eq_false_iff, ne_eq, ih, live]
    rcases Nat.mod_two_eq_zero_or_one t with ht | ht <;> omega

lemma a_eq (n : ℕ) :
    a n = ∑ k ∈ Finset.range (2 * n + 1), if k % 2 = n % 2 then 2 ^ (2 * n - k) else 0 := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.mp hk
  have hs : state n ((k : ℤ) - n) = true ↔ k % 2 = n % 2 := by
    rw [state_iff, live]; omega
  by_cases h : k % 2 = n % 2
  · simp [hs.mpr h, h]
  · simp [Bool.eq_false_iff.mpr (mt hs.mp h), h]

lemma a_step (n : ℕ) : a (n + 2) = 16 * a n + if n % 2 = 0 then 5 else 10 := by
  simp only [a_eq]
  rw [show 2 * (n + 2) + 1 = 2 * n + 1 + 1 + 1 + 1 + 1 by omega]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
  have hpre : ∑ k ∈ Finset.range (2 * n + 1),
        (if k % 2 = (n + 2) % 2 then 2 ^ (2 * (n + 2) - k) else 0) =
      16 * ∑ k ∈ Finset.range (2 * n + 1),
        if k % 2 = n % 2 then 2 ^ (2 * n - k) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    rw [show (n + 2) % 2 = n % 2 by omega, show 2 * (n + 2) - k = 2 * n - k + 4 by omega, pow_add]
    split_ifs <;> ring
  rw [hpre]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;>
    simp [show (2 * n + 1) % 2 = 1 by omega, show (2 * n + 2) % 2 = 0 by omega,
      show (2 * n + 3) % 2 = 1 by omega, show (2 * n + 4) % 2 = 0 by omega,
      show (n + 2) % 2 = n % 2 by omega, hn,
      show 2 * (n + 2) - (2 * n + 1) = 3 by omega,
      show 2 * (n + 2) - (2 * n + 2) = 2 by omega,
      show 2 * (n + 2) - (2 * n + 3) = 1 by omega,
      show 2 * (n + 2) - (2 * n + 4) = 0 by omega]

lemma closed (n : ℕ) :
    6 * (a n : ℤ) = (-1) ^ n + 3 * 2 ^ (2 * n + 1) + (-1) ^ n * 2 ^ (2 * n + 1) - 3 :=
  match n with
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
    have ih := closed n
    have hs : (a (n + 2) : ℤ) = 16 * a n + if n % 2 = 0 then 5 else 10 := by
      exact_mod_cast a_step n
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have hp : (-1 : ℤ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
      simp only [show (2 * m) % 2 = 0 by omega, ↓reduceIte,
        show 2 * (2 * m + 2) + 1 = (2 * (2 * m) + 1) + 4 by omega, pow_add, hp] at ih hs ⊢
      norm_num at ih ⊢
      linarith
    · have hp : (-1 : ℤ) ^ (2 * m + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      simp only [show (2 * m + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte,
        show 2 * (2 * m + 1 + 2) + 1 = (2 * (2 * m + 1) + 1) + 4 by omega, pow_add, hp] at ih hs ⊢
      norm_num at ih ⊢
      linarith

lemma recur (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 17 * a (n - 2) - 16 * a (n - 4) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h1 : a (m + 4) = 16 * a (m + 2) + if m % 2 = 0 then 5 else 10 := by
    simpa [show (m + 2) % 2 = m % 2 by omega] using a_step (m + 2)
  have h2 := a_step m
  simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega]
  omega

end OMA.P_oeis_a266873

open OMA.S_oeis_a266873 OMA.P_oeis_a266873 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266873.main := by
  refine ⟨closed, recur, ?_⟩
  have v0 : a 0 = 1 := by decide
  have v1 : a 1 = 2 := by decide
  have v2 : a 2 = 21 := by simpa [v0] using a_step 0
  have v3 : a 3 = 42 := by simpa [v1] using a_step 1
  set F : PowerSeries ℤ := mk fun n => (a n : ℤ)
  have hL : F * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X)) =
      F - (17 : ℤ) • (F * X ^ 2) + (16 : ℤ) • (F * X ^ 4) := by
    simp only [zsmul_eq_mul]; push_cast; ring
  have hR : ((1 + 2 * X) * (1 + 4 * X ^ 2) : PowerSeries ℤ) =
      (1 : ℤ) • X ^ 0 + (2 : ℤ) • X ^ 1 + (4 : ℤ) • X ^ 2 + (8 : ℤ) • X ^ 3 := by
    simp only [zsmul_eq_mul]; push_cast; ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', F, coeff_mk, coeff_X_pow, smul_eq_mul]
  rcases n with _ | _ | _ | _ | n
  · simp [v0]
  · simp [v1]
  · simp [v0, v2]
  · simp [v1, v3]
  · have hr := recur (n + 4) (by omega)
    rw [show n + 1 + 1 + 1 + 1 = n + 4 by omega]
    simp only [show 2 ≤ n + 4 by omega, show 4 ≤ n + 4 by omega,
      show n + 4 - 2 = n + 2 by omega, show n + 4 - 4 = n by omega,
      show n + 4 ≠ 0 by omega, show n + 4 ≠ 1 by omega,
      show n + 4 ≠ 2 by omega, show n + 4 ≠ 3 by omega, ↓reduceIte] at hr ⊢
    linarith
