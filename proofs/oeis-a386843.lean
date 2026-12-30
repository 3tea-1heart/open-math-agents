import OMAStatements.S_oeis_a386843

/-!
# OEIS A386843

Reflect the summation index and normalize each term by the central factorial ratio. The rational Gosper certificate telescopes to zero at both endpoints, proving the second-order recurrence. Its two consecutive instances yield the third-order recurrence.

Source: https://oeis.org/A386843
-/

open Finset
open OMA.S_oeis_a386843

private def fac (n : ℕ) : ℚ := n.factorial
private theorem fac_pos (n : ℕ) : 0 < fac n := by
  simp [fac, Nat.factorial_pos]
private theorem fac_step (n : ℕ) : fac (n+1) = (n+1:ℚ)*fac n := by
  simp [fac, Nat.factorial_succ]

private theorem chooseQ (n k : ℕ) (h : k ≤ n) :
    (n.choose k : ℚ) = fac n / (fac k * fac (n-k)) := by
  apply (eq_div_iff (mul_ne_zero (fac_pos _).ne' (fac_pos _).ne')).2
  rw [← mul_assoc]
  unfold fac
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial h

private def pref (n : ℕ) : ℚ := fac (2*n+2) / (fac n)^2
private def F (n k : ℕ) : ℚ :=
  (n.choose k : ℚ)*pref n / (((n:ℚ)+k+1)*(n+k+2))

private theorem represent (n : ℕ) : (a n : ℚ) = ∑ k ∈ range (n+1), F n k := by
  unfold a
  push_cast
  rw [← sum_range_reflect]
  apply sum_congr rfl
  intro k hk
  have h : k ≤ n := by simpa using hk
  simp only [Nat.add_sub_cancel]
  rw [show 2*n-(n-k)=n+k by omega, Nat.sub_sub_self h]
  unfold F pref
  rw [chooseQ _ _ (by omega), chooseQ (n+k) k (by omega), chooseQ n k h]
  rw [show 2*n+2-(n-k)=(n+k+1)+1 by omega, show n+k-k=n by omega]
  rw [fac_step (n+k+1), fac_step (n+k)]
  push_cast
  field_simp [ne_of_gt (fac_pos _)]; ring

private theorem pref_step (n : ℕ) :
    pref (n+1) = pref n * ((2*(n:ℚ)+4)*(2*n+3))/(n+1)^2 := by
  unfold pref
  rw [show 2*(n+1)+2=((2*n+2)+1)+1 by omega, fac_step ((2*n+2)+1), fac_step (2*n+2), fac_step n]
  push_cast
  field_simp [ne_of_gt (fac_pos _)]; ring

private theorem choose_back (n k : ℕ) :
    (n.choose k : ℚ) = ((n+1).choose k : ℚ)*((n:ℚ)+1-k)/(n+1) := by
  by_cases h : k ≤ n+1
  · apply (eq_div_iff (by positivity)).2
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, ← Nat.cast_sub h]
    exact_mod_cast Nat.choose_mul_succ_eq n k
  · rw [Nat.choose_eq_zero_of_lt (show n < k by omega), Nat.choose_eq_zero_of_lt (show n+1 < k by omega)]
    simp

private theorem choose_right (n k : ℕ) :
    (n.choose (k+1) : ℚ) = (n.choose k : ℚ)*((n:ℚ)-k)/(k+1) := by
  by_cases h : k ≤ n
  · apply (eq_div_iff (by positivity)).2
    rw [← Nat.cast_sub h]
    exact_mod_cast Nat.choose_succ_right_eq n k
  · rw [Nat.choose_eq_zero_of_lt (show n < k+1 by omega), Nat.choose_eq_zero_of_lt (show n < k by omega)]
    simp

-- Combine the shifts before clearing denominators. Every term uses
-- the same prefactor and the same binomial coefficient.
private def G (n k : ℕ) : ℚ :=
  let x : ℚ := n
  let y : ℚ := k
  F (n+2) k * y*(x+1)*(x+2)*(y+x+4)*(y^2-4*y*x-3*y-5*x^2-25*x-28) /
    (2*(x+3)*(2*x+5)*(y+x+1)*(y+x+2))

set_option maxHeartbeats 1200000 in
private lemma step (n k : ℕ) :
    ((n:ℚ)+2)*(n+1)*F (n+2) k - (7*(n+2)-5)*(n+1)*F (n+1) k -
    4*(n+2)*(2*(n+2)-1)*F n k = G n (k+1)-G n k := by
  dsimp only [G,F]
  rw [choose_back n k,choose_back (n+1) k,choose_right (n+2) k,pref_step (n+1),pref_step n]
  push_cast
  field_simp
  ring

private theorem Fzero {n k : ℕ} (h : n < k) : F n k = 0 := by
  simp [F, Nat.choose_eq_zero_of_lt h]

private theorem rec2 (n : ℕ) :
    ((n:ℚ)+2)*(n+1)*(a (n+2):ℚ) - (7*(n+2)-5)*(n+1)*(a (n+1):ℚ) -
    4*(n+2)*(2*(n+2)-1)*(a n:ℚ) = 0 := by
  have extend (m : ℕ) (hm : m ≤ n+2) : (a m : ℚ) = ∑ k ∈ range (n+3), F m k := by
    rw [represent]
    apply sum_subset (range_mono (by omega))
    intro k _ hk
    exact Fzero (not_lt.mp (mt mem_range.mpr hk))
  rw [extend n (by omega), extend (n+1) (by omega), represent]
  simp_rw [mul_sum, ← sum_sub_distrib, step, sum_range_sub]
  simp [G,Fzero (show n+2<n+3 by omega)]

private theorem recZ (k : ℕ) : ((k:ℤ)+2)*(k+1)*a (k+2) -
    (7*(k+2)-5)*(k+1)*a (k+1) - 4*(k+2)*(2*(k+2)-1)*a k = 0 := by
  exact_mod_cast rec2 k

theorem OMA.solution : type_of% @OMA.S_oeis_a386843.main := by
  constructor
  · intro k
    dsimp
    apply mul_left_cancel₀ (show (k:ℤ)+2 ≠ 0 by omega)
    rw [mul_zero]
    have h := recZ (k+1)
    push_cast at h
    linear_combination 5*h - 4 * recZ k
  · intro k
    dsimp
    linear_combination recZ k
