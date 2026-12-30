import OMAStatements.S_mo_490637_c2

namespace OMA.P_mo_490637_c2
open Finset

/-- The k-th term. -/
def t (n k : ℕ) : ℤ := (Nat.centralBinom k : ℤ) * (Nat.choose (n - 2 * k) k : ℤ)

/-- The full sum. -/
def A (n : ℕ) : ℤ := ∑ k ∈ range (n / 3 + 1), t n k

lemma t_zero (n k : ℕ) (h : n < 3 * k) : t n k = 0 := by
  unfold t
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma A_eq (n K : ℕ) (h : n < 3 * K) : A n = ∑ k ∈ range K, t n k := by
  unfold A
  apply sum_subset
  · intro k hk
    simp only [mem_range] at *
    omega
  · intro k _ hk
    apply t_zero
    simp only [mem_range] at hk
    omega

/-- The telescoping certificate, for the index n + 4. -/
def G (n k : ℕ) : ℤ := (k : ℤ) * (Nat.centralBinom k : ℤ) *
  (3 * ((Nat.choose (n + 4 - 2 * k) k : ℤ) - Nat.choose (n + 3 - 2 * k) k)
    - 2 * ((Nat.choose (n + 3 - 2 * k) k : ℤ) - Nat.choose (n + 2 - 2 * k) k))

lemma ch (M k : ℕ) : ((M : ℤ) + 1 - k) * (Nat.choose (M + 1) k : ℤ)
    = ((M : ℤ) + 1) * (Nat.choose M k : ℤ) := by
  rcases Nat.lt_or_ge (M + 1) k with h | h
  · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · have := Nat.choose_mul_succ_eq M k
    have h2 : ((M.choose k * (M + 1) : ℕ) : ℤ) = (((M + 1).choose k * (M + 1 - k) : ℕ) : ℤ) := by
      rw [this]
    push_cast [Nat.cast_sub h] at h2
    linarith

lemma pas (M k : ℕ) (hk : 2 * (k + 1) ≤ M) :
    (Nat.choose (M + 1 - 2 * (k + 1)) (k + 1) : ℤ) - Nat.choose (M - 2 * (k + 1)) (k + 1)
      = Nat.choose (M - 2 * (k + 1)) k := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 * (k + 1) + N + 1 - 2 * (k + 1) = N + 1 by omega,
    show 2 * (k + 1) + N - 2 * (k + 1) = N by omega, Nat.choose_succ_succ]
  push_cast
  ring

lemma G_succ (n k : ℕ) (h : 2 * k ≤ n) : G n (k + 1) = (4 * (k : ℤ) + 2) * (Nat.centralBinom k : ℤ) *
    (3 * (Nat.choose (n + 1 - 2 * k) k : ℤ) - 2 * Nat.choose (n - 2 * k) k) := by
  have hc : ((k : ℤ) + 1) * (Nat.centralBinom (k + 1) : ℤ) = 2 * (2 * k + 1) * Nat.centralBinom k := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have h1 := pas (n + 3) k (by omega)
  have h2 := pas (n + 2) k (by omega)
  rw [show n + 3 - 2 * (k + 1) = n + 1 - 2 * k by omega] at h1
  rw [show n + 2 - 2 * (k + 1) = n - 2 * k by omega,
    show n + 2 + 1 - 2 * (k + 1) = n + 1 - 2 * k by omega] at h2
  unfold G
  rw [show n + 3 - 2 * (k + 1) = n + 1 - 2 * k by omega,
    show n + 2 - 2 * (k + 1) = n - 2 * k by omega]
  rw [show n + 3 + 1 - 2 * (k + 1) = n + 4 - 2 * (k + 1) by omega] at h1
  rw [h1, h2]
  push_cast
  linear_combination (3 * (Nat.choose (n + 1 - 2 * k) k : ℤ) - 2 * Nat.choose (n - 2 * k) k) * hc

/-- The recurrence operator applied to a sequence. -/
def L (f : ℕ → ℤ) (n : ℕ) : ℤ := ((n : ℤ) + 4) * f (n + 4) - (2 * n + 7) * f (n + 3)
  + (n + 3) * f (n + 2) - (4 * n + 10) * f (n + 1) + (4 * n + 8) * f n

lemma term (n k : ℕ) (h : 2 * k ≤ n) : L (fun i => t i k) n = G n k - G n (k + 1) := by
  rw [G_succ n k h]
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold L G t
  simp only [show 2 * k + M + 4 - 2 * k = M + 3 + 1 by omega,
    show 2 * k + M + 3 - 2 * k = M + 2 + 1 by omega,
    show 2 * k + M + 2 - 2 * k = M + 1 + 1 by omega,
    show 2 * k + M + 1 - 2 * k = M + 1 by omega,
    show 2 * k + M - 2 * k = M by omega]
  have r0 := ch M k
  have r2 := ch (M + 2) k
  have r3 := ch (M + 3) k
  push_cast at *
  linear_combination (Nat.centralBinom k : ℤ) * (r3 - r2 - 4 * r0)

lemma tele (n K : ℕ) (h : 2 * K ≤ n + 2) :
    ∑ k ∈ range K, L (fun i => t i k) n = - G n K := by
  induction K with
  | zero => simp [G]
  | succ K ih => rw [sum_range_succ, ih (by omega), term n K (by omega)]; ring

lemma G_zero (n K : ℕ) (h : n + 4 < 3 * K) : G n K = 0 := by
  unfold G
  rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega),
    Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma recA (n : ℕ) (h : 6 ≤ n) : L A n = 0 := by
  have hK := tele n ((n + 4) / 3 + 1) (by omega)
  rw [G_zero n _ (by omega)] at hK
  unfold L at *
  rw [A_eq (n + 4) ((n + 4) / 3 + 1) (by omega), A_eq (n + 3) ((n + 4) / 3 + 1) (by omega),
    A_eq (n + 2) ((n + 4) / 3 + 1) (by omega), A_eq (n + 1) ((n + 4) / 3 + 1) (by omega),
    A_eq n ((n + 4) / 3 + 1) (by omega)]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  simpa using hK

/-- The quantity to be bounded below, for the index n + 1. -/
def c (n : ℕ) : ℤ := 2 * A n - A (n + 1)

lemma inv (n : ℕ) (h : 9 ≤ n) : 0 < A n ∧ 0 < c n ∧ ((n : ℤ) + 1) * c n ≤ 2 * A n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 25 with h25 | h25
    · have key : ∀ n ∈ Finset.Icc 9 24, 0 < A n ∧ 0 < c n ∧ ((n : ℤ) + 1) * c n ≤ 2 * A n := by
        decide +kernel
      exact key n (Finset.mem_Icc.2 ⟨h, by omega⟩)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      obtain ⟨p0, q0, s0⟩ := ih m (by omega) (by omega)
      obtain ⟨p1, q1, s1⟩ := ih (m + 1) (by omega) (by omega)
      obtain ⟨p2, q2, s2⟩ := ih (m + 2) (by omega) (by omega)
      have hr := recA m (by omega)
      have hm : (22 : ℤ) ≤ m := by exact_mod_cast (by omega : 22 ≤ m)
      unfold L at hr
      have e0 : c m = 2 * A m - A (m + 1) := rfl
      have e1 : c (m + 1) = 2 * A (m + 1) - A (m + 2) := rfl
      have e2 : c (m + 2) = 2 * A (m + 2) - A (m + 3) := rfl
      have e3 : c (m + 3) = 2 * A (m + 3) - A (m + 4) := rfl
      have key : ((m : ℤ) + 4) * c (m + 3) = A (m + 3) - (m + 3) * c (m + 1) + (2 * m + 4) * c m := by
        rw [e0, e1, e3]; linear_combination -hr
      push_cast at *
      have b0 : 22 * c m ≤ (m : ℤ) * c m := by nlinarith
      have b1 : 22 * c (m + 1) ≤ (m : ℤ) * c (m + 1) := by nlinarith
      have b2 : 22 * c (m + 2) ≤ (m : ℤ) * c (m + 2) := by nlinarith
      have hpos : 0 < ((m : ℤ) + 4) * c (m + 3) := by
        rw [key]; linarith
      have hup : ((m : ℤ) + 4) * c (m + 3) ≤ 2 * A (m + 3) := by
        rw [key]; linarith
      refine ⟨by linarith, ?_, by linarith⟩
      exact pos_of_mul_pos_right hpos (by linarith)

lemma cpos (n : ℕ) (h : 6 ≤ n) : 1 ≤ c n := by
  rcases Nat.lt_or_ge n 9 with h9 | h9
  · have key : ∀ n ∈ Finset.Icc 6 8, 1 ≤ c n := by decide +kernel
    exact key n (Finset.mem_Icc.2 ⟨h, by omega⟩)
  · have := (inv n h9).2.1
    omega

lemma cb (k : ℕ) (h : 1 ≤ k) : (Nat.centralBinom k : ℤ) = 2 * (Nat.choose (2 * k - 1) k : ℤ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * (j + 1) = 2 * j + 1 + 1 by ring,
    Nat.choose_succ_succ, show 2 * j + 1 + 1 - 1 = 2 * j + 1 by omega,
    ← Nat.choose_symm_half j]
  push_cast
  ring

lemma A_split (n K : ℕ) (h : n < 3 * (K + 1)) :
    A n = 1 + 2 * ∑ k ∈ Icc 1 K, (Nat.choose (2 * k - 1) k : ℤ) * (Nat.choose (n - 2 * k) k : ℤ) := by
  rw [A_eq n (K + 1) h, sum_range_eq_add_Ico _ (by omega), mul_sum]
  congr 1
  · simp [t]
  · apply sum_congr
    · ext k; simp only [mem_Ico, mem_Icc]; omega
    · intro k hk
      unfold t
      rw [cb k (by simp only [mem_Icc] at hk; omega)]
      ring

lemma int_ineq (n : ℕ) (h : 7 ≤ n) :
    ∑ k ∈ Icc 1 (n / 3), (Nat.choose (2 * k - 1) k : ℤ) * (Nat.choose (n - 2 * k) k : ℤ) ≤
    2 * ∑ k ∈ Icc 1 (n / 3), (Nat.choose (2 * k - 1) k : ℤ) * (Nat.choose (n - 1 - 2 * k) k : ℤ) := by
  have h1 := A_split n (n / 3) (by omega)
  have h2 := A_split (n - 1) (n / 3) (by omega)
  have h3 := cpos (n - 1) (by omega)
  unfold c at h3
  rw [show n - 1 + 1 = n by omega] at h3
  linarith

end OMA.P_mo_490637_c2

open OMA.S_mo_490637_c2 OMA.P_mo_490637_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_490637_c2.main := by
  intro n hn
  have h := int_ineq n hn
  have h' : ∑ k ∈ Finset.Icc 1 (n / 3), (Nat.choose (2 * k - 1) k : ℝ) * (Nat.choose (n - 2 * k) k : ℝ) ≤
    2 * ∑ k ∈ Finset.Icc 1 (n / 3), (Nat.choose (2 * k - 1) k : ℝ) * (Nat.choose (n - 1 - 2 * k) k : ℝ) := by
    exact_mod_cast h
  have e : ∀ f : ℕ → ℝ, E (n / 3) f = (∑ k ∈ Finset.Icc 1 (n / 3), (Nat.choose (2 * k - 1) k : ℝ) * f k)
      / ∑ j ∈ Finset.Icc 1 (n / 3), (Nat.choose (2 * j - 1) j : ℝ) := by
    intro f
    unfold E P
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [ge_iff_le, e, e, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h' (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
