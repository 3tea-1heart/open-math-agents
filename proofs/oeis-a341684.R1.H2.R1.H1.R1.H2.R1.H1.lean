import OMAReductions.R_oeis_a341684_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
/-! Count matching windows with a sign for the following digit.
After shifting all starts by one, the gain from distinguishing the
preceding digit is a sum of squares, one for each middle word. -/

open Finset OMA.S_oeis_a341684

private noncomputable def word (k i : ℕ) (r : Fin k) := digit (i + r.val)

private noncomputable def bitSign (i : ℕ) : ℝ :=
  if digit i = 0 then 1 else -1

private lemma signs (j i : ℕ) :
    bitSign j * bitSign i = 2 * (if digit j = digit i then (1 : ℝ) else 0) - 1 := by
  have h (x : ℕ) : digit x = 0 ∨ digit x = 1 := by
    unfold digit
    omega
  rcases h j with hj|hj <;> rcases h i with hi|hi <;> norm_num [bitSign, hj, hi]

private noncomputable def K (k i j : ℕ) : ℝ := by
  classical
  exact if word k j = word k i then bitSign (j+k) * bitSign (i+k) else 0

private lemma shift_one (n : ℕ) (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    ∑ i ∈ range n, f i ≤ ∑ i ∈ range n, f (i+1) + 2 := by
  have e := (sum_range_succ f n).symm.trans (sum_range_succ' f n)
  linarith [(abs_le.mp (hf 0)).2, (abs_le.mp (hf n)).1]

private lemma shift (k n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, K k i j ≤
      ∑ i ∈ range n, ∑ j ∈ range n, K k (i+1) (j+1) + 4 * (n : ℝ) := by
  have b (i j : ℕ) : |K k i j| ≤ 1 := by
    unfold K
    split
    · simp [signs]
      split <;> norm_num
    · norm_num
  have h₁ := sum_le_sum (s := range n)
    (fun j _ => shift_one n (fun i => K k i j) (fun i => b i j))
  have h₂ := sum_le_sum (s := range n)
    (fun i _ => shift_one n (K k (i+1)) (b (i+1)))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h₁ h₂
  rw [sum_comm, sum_comm (f := fun j i => K k (i+1) j)] at h₁
  linarith

private lemma squares {α : Type} [DecidableEq α] (w : ℕ → α) (x : ℕ → ℝ) (s : Finset ℕ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, if w j = w i then x j * x i else 0 := by
  rw [← sum_fiberwise_of_maps_to (g := w) (t := s.image w)
    (fun i hi => mem_image_of_mem w hi)]
  refine sum_nonneg fun a _ => ?_
  have e : (∑ i ∈ s with w i = a, ∑ j ∈ s, if w j = w i then x j * x i else 0) =
      (∑ i ∈ s with w i = a, x i) ^ 2 := by
    rw [sq, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [(mem_filter.mp hi).2, sum_mul, sum_filter]
  rw [e]
  exact sq_nonneg _

private lemma gain (k n : ℕ) :
    ∑ i ∈ range n, ∑ j ∈ range n, K k (i+1) (j+1) ≤
      2 * ∑ i ∈ range n, ∑ j ∈ range n, K (k+1) i j := by
  classical
  have eq (i j : ℕ) : word (k+1) j = word (k+1) i ↔
      digit j = digit i ∧ word k (j+1) = word k (i+1) := by
    simp only [funext_iff, word]
    rw [Fin.forall_fin_succ]
    simp [Fin.val_succ, add_assoc, add_comm 1]
  let x (i : ℕ) := bitSign i * bitSign (i+(k+1))
  have h := squares (fun i => word k (i+1)) x (range n)
  apply sub_nonneg.mp
  refine h.trans (le_of_eq ?_)
  simp only [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [K, eq, x, add_assoc, add_comm 1 k]
  by_cases e : word k (j+1) = word k (i+1)
  · simp only [e, and_true, if_true]
    rw [mul_mul_mul_comm, signs j i]
    split <;> ring
  · simp [e]

theorem OMA.solution : OMA.R_oeis_a341684_R1_H2_R1_H1_R1_H2_R1.H1 := by
  classical
  unfold OMA.R_oeis_a341684_R1_H2_R1_H1_R1_H2_R1.H1
  intro C k n
  have eq (m : ℕ) : 2 * C (m+1) n - C m n =
      ∑ i ∈ range n, ∑ j ∈ range n, K m i j := by
    dsimp only [C]
    simp only [← sum_boole, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [Fin.forall_fin_succ' (n := m), Fin.val_castSucc, Fin.val_last, K, funext_iff, word, signs]
    split_ifs <;> first | ring1 | tauto
  rw [eq k, show k+2 = (k+1)+1 by rfl, eq (k+1)]
  exact (shift k n).trans (add_le_add_left (gain k n) _)
