import OMAReductions.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3

section
open Finset Real OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3

namespace OMA.P_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3_H2

def rowTerm (c : ℤ) (n k : ℕ) : ℤ :=
  let s := (c * (2 * (k : ℤ) + 1) % (n : ℤ)).toNat
  (if n ≤ 2 * s then 1 else 0) - (s % 2 : ℕ)

-- Initial sums of a row, from any starting point, are at least minus half a period.
lemma row_sum_ge (c : ℤ) {n : ℕ} (hn : Odd n) (q t : ℕ) :
    -(n : ℝ) / 2 ≤ ∑ j ∈ range t, (rowTerm c n (q + j) : ℝ) := by
  suffices -(n : ℤ) ≤ 2 * ∑ j ∈ range t, rowTerm c n (q + j) by
    rw [div_le_iff₀' two_pos]; exact_mod_cast this
  have hper (k : ℕ) : rowTerm c n (n + k) = rowTerm c n k := by
    unfold rowTerm
    rw [show c * (2 * ((n + k : ℕ) : ℤ) + 1) = c * (2 * k + 1) + n * (2 * c) by push_cast; ring,
      Int.add_mul_emod_self_left]
  have hterm (k : ℕ) : -1 ≤ rowTerm c n k ∧ rowTerm c n k ≤ 1 := by
    unfold rowTerm; dsimp only; split_ifs <;> omega
  have h0 : ∑ j ∈ range n, rowTerm c n (q + j) = 0 := by
    have hz : ∑ j ∈ range n, rowTerm c n j = 0 := centered_row c hn
    have h := sum_range_add (rowTerm c n) n q
    rw [add_comm, sum_range_add] at h
    simpa [hz, hper] using h
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    obtain ht | ht := le_or_gt t n
    · have h1 := card_nsmul_le_sum (range t) (fun j => rowTerm c n (q + j)) (-1)
        fun j _ => (hterm _).1
      have h2 := sum_le_card_nsmul (range (n - t)) (fun x => rowTerm c n (q + (t + x))) 1
        fun x _ => (hterm _).2
      have h3 := sum_range_add (fun j => rowTerm c n (q + j)) t (n - t)
      rw [Nat.add_sub_cancel' ht, h0] at h3
      simp at h1 h2
      omega
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht.le
      rw [sum_range_add, h0, zero_add]
      simpa only [add_left_comm q, hper] using ih s (by have := hn.pos; omega)

-- Abel summation with decreasing weights and initial sums bounded below.
lemma abel_row (f w : ℕ → ℝ) (B : ℝ) (hS : ∀ k, B ≤ ∑ i ∈ range (k + 1), f i) (m : ℕ)
    (hw : ∀ j < m, w (j + 1) ≤ w j) :
    (∑ i ∈ range (m + 1), f i - B) * w m ≤ ∑ j ∈ range (m + 1), f j * w j - B * w 0 := by
  induction m with
  | zero => simp [sub_mul]
  | succ m ih =>
    have := mul_le_mul_of_nonneg_left (hw m (by omega)) (sub_nonneg.2 (hS m))
    rw [sum_range_succ f (m + 1), sum_range_succ _ (m + 1)]
    linarith [ih fun j hj => hw j (by omega)]

end OMA.P_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3_H2

open OMA.P_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3_H2

theorem OMA.solution : OMA.R_Arxiv_2501_03234_conjecture_1_1_R2_H1_R3.H2 :=
by
  intro p hp hp2 n hn K D
  obtain ⟨hn', hno⟩ := mem_filter.1 hn
  have hn1 := hno.pos
  have hnm := Nat.odd_iff.1 hno
  have hpm := Nat.odd_iff.1 (hp.odd_of_ne_two hp2.ne')
  obtain h7 | h7 := le_or_gt p (7 * n)
  · rw [sum_eq_zero fun u hu => ?_]
    · positivity
    rw [mem_filter, mem_Ico] at hu
    simp [D, show u < 7 * n by omega]
  obtain ⟨q, hq⟩ : ∃ q, 7 * n = 2 * q + 1 := ⟨7 * n / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, p = 2 * (q + m) + 3 := ⟨(p - 7 * n) / 2 - 1, by omega⟩
  have hT (u) (hu : u ∈ Ico 1 p) : 0 < tan (π * u / (2 * p)) :=
    tan_pos_of_pos_of_lt_pi_div_two (angle_bounds hu).1 (angle_bounds hu).2
  have hK0 (u) (hu : u ∈ Ico 1 p) : 0 < K u := by
    simpa only [K, ← tan_inv_eq_cot] using inv_pos.2 (hT u hu)
  have hU (u) (hu : u ∈ Ico 1 p) : K u ≤ 2 * p / (3 * u) := by
    have : (0 : ℝ) < u := by exact_mod_cast (mem_Ico.1 hu).1
    simp only [K, ← tan_inv_eq_cot]
    refine (inv_anti₀ (angle_bounds hu).1
      (le_tan (angle_bounds hu).1.le (angle_bounds hu).2)).trans ?_
    rw [inv_div]
    gcongr
    exact pi_gt_three.le
  have hsum : ∑ u ∈ (Ico 1 p).filter Odd, D u * K n * K u =
      (∑ j ∈ range (m + 1), (rowTerm (-Nat.gcdA p n) n (q + j) : ℝ) * K (2 * (q + j) + 1)) * K n := by
    rw [sum_mul]
    symm
    refine sum_of_injOn (fun j => 2 * (q + j) + 1) (fun a _ b _ h => by simpa using h)
      (fun j hj => ?_) (fun u hu h => ?_) (fun j _ => ?_)
    · simp [Nat.odd_iff] at hj ⊢; omega
    · rw [mem_filter, mem_Ico, Nat.odd_iff] at hu
      have : u < 7 * n := by
        by_contra
        exact h ⟨u / 2 - q, by simp; omega, by simp; omega⟩
      simp [D, this]
    · dsimp only [D, rowTerm]
      rw [if_neg (show ¬ 2 * (q + j) + 1 < 7 * n by omega), mul_right_comm]
      norm_cast
  have hS (k) := row_sum_ge (-Nat.gcdA p n) hno q (k + 1)
  have hab := abel_row _ (fun j => K (2 * (q + j) + 1)) _ hS m fun j hj => by
    have h : 2 * (q + j) + 1 ∈ Ico 1 p := by simp; omega
    simp only [K, ← tan_inv_eq_cot]
    exact inv_anti₀ (hT _ h) (tan_lt_tan_of_nonneg_of_lt_pi_div_two (angle_bounds h).1.le
      (angle_bounds (show 2 * (q + (j + 1)) + 1 ∈ Ico 1 p by simp; omega)).2 (by gcongr; omega)).le
  have h1 := mul_nonneg ((mul_nonneg (sub_nonneg.2 (hS m))
    (hK0 (2 * (q + m) + 1) (by simp; omega)).le).trans hab) (hK0 n hn').le
  simp only [add_zero, ← hq] at h1
  have h2 : 25 * ((n : ℝ) / 2 * (K (7 * n) * K n)) ≤ p * (p / n : ℕ) := by
    have h3 := mul_le_mul (hU (7 * n) (by simp; omega)) (hU n hn') (hK0 n hn').le (by positivity)
    push_cast at h3
    have := Nat.lt_floor_add_one ((p : ℝ) / n)
    rw [Nat.floor_div_eq_div] at this
    have : (7 : ℝ) ≤ (p / n : ℕ) := by
      exact_mod_cast (Nat.le_div_iff_mul_le hn1).2 h7.le
    calc _ ≤ 25 * ((n : ℝ) / 2 * (2 * p / (3 * (7 * n)) * (2 * p / (3 * n)))) := by gcongr
      _ = p * (p / n * (50 / 63)) := by field_simp; ring
      _ ≤ _ := by gcongr; linarith
  rw [hsum]
  linarith

end
