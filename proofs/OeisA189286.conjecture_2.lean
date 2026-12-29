import FormalConjectures.OEIS.«189286»

-- First proof: @Genbox. Previous shorter proofs: @jacklarmer and @JHFYZ.
-- Source: https://oeis.org/A189286, Zhi-Wei Sun, conjecture (i).
-- Apply Vandermonde twice to bound every convolution term by the endpoint.
-- A single polynomial comparison then controls both sides of the limit.

open Filter Topology Finset OeisA189286

/-- Polynomial slack of any fixed degree disappears on taking nth roots.
This also applies to the standard elementary bounds on Catalan numbers. -/
lemma OMA.root_comparison (x : ℕ → ℝ) (k : ℕ) {L : ℝ} (hl : 0 < L)
    (h : ∀ᶠ n : ℕ in atTop, L^n/(n:ℝ)^k ≤ x n ∧ x n ≤ (n:ℝ)^k*L^n) :
    Tendsto (fun n : ℕ => x n ^ (1/(n:ℝ))) atTop (𝓝 L) := by
  have p : Tendsto (fun n : ℕ => ((n:ℝ)^k)^(1/(n:ℝ))) atTop (𝓝 1) := by
    simp_rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), ← mul_div_assoc, mul_one]
    simpa [Function.comp_def] using (tendsto_rpow_div_mul_add k 1 0 zero_ne_one).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have l := (tendsto_const_nhds (x := L)).div p one_ne_zero
  have r := p.mul_const L
  rw [div_one] at l
  rw [one_mul] at r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' l r ?_ ?_ <;>
    filter_upwards [h, eventually_gt_atTop 0] with n hn hn'
  · have b := Real.rpow_le_rpow (by positivity) hn.1 (show 0 ≤ 1/(n:ℝ) by positivity)
    rwa [Real.div_rpow (by positivity) (by positivity), one_div,
      Real.pow_rpow_inv_natCast hl.le hn'.ne', ← one_div] at b
  · have b := Real.rpow_le_rpow ((by positivity : (0:ℝ) ≤ L^n/(n:ℝ)^k).trans hn.1) hn.2
      (show 0 ≤ 1/(n:ℝ) by positivity)
    rwa [Real.mul_rpow (by positivity) (by positivity), one_div,
      Real.pow_rpow_inv_natCast hl.le hn'.ne', ← one_div] at b

theorem OMA.solution : type_of% @OeisA189286.conjecture_2 := by
  refine root_comparison (fun n => a n) 4 (by norm_num) ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  let B (n : ℕ) := (3*n).choose n
  let T (n : ℕ) := (6*n).choose (3*n)*B n
  let S := ∑ i ∈ range (n+1), T i*T (n-i)
  have v (m n i j : ℕ) : m.choose i*n.choose j ≤ (m+n).choose (i+j) := by
    rw [Nat.add_choose_eq]
    exact single_le_sum (f := fun p : ℕ × ℕ => m.choose p.1*n.choose p.2)
      (fun _ _ => Nat.zero_le _) (HasAntidiagonal.mem_antidiagonal.mpr (Eq.refl (i+j)) :
        (i,j) ∈ HasAntidiagonal.antidiagonal (i+j))
  have lo : T n ≤ S := by
    simpa [T,B] using single_le_sum (f := fun i => T i*T (n-i))
      (fun _ _ => Nat.zero_le _) (self_mem_range_succ n)
  have hi : S ≤ (n+1)*T n := by
    refine (sum_le_sum (g := fun _ => T n) fun i h => ?_).trans_eq (by simp)
    have := mem_range.mp h
    unfold T B
    rw [mul_mul_mul_comm]
    apply Nat.mul_le_mul <;> apply (v _ _ _ _).trans_eq <;> congr 1 <;> omega
  have den : 0 < (2*n-1)*B n := Nat.mul_pos (by omega) (Nat.choose_pos (by omega))
  rw [show (a n : ℝ) = S / (↑((2*n-1)*B n):ℝ) by
        simp [a,tTerm,S,T,B,Nat.cast_sub (show 1 ≤ 2*n by omega)],
      div_le_div_iff₀ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
  norm_cast
  have big : 16*n^2 ≤ n^4 := by nlinarith [Nat.mul_le_mul_right (n^2) (show 16 ≤ n^2 by nlinarith)]
  constructor
  · have c := Nat.four_pow_le_two_mul_add_one_mul_central_binom (3*n)
    rw [pow_mul, show 2*(3*n) = 6*n by omega] at c
    calc
      _ ≤ (6*n+1)*(6*n).choose (3*n)*((2*n-1)*B n) := Nat.mul_le_mul_right _ c
      _ = T n*((6*n+1)*(2*n-1)) := by unfold T; ring
      _ ≤ _ := Nat.mul_le_mul lo (by nlinarith [Nat.mul_le_mul_left (6*n+1) (Nat.sub_le (2*n) 1)])
  · have c := Nat.choose_le_two_pow (6*n) (3*n)
    rw [pow_mul] at c
    calc
      _ ≤ (n+1)*(64^n*B n) := hi.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ c))
      _ ≤ n^4*(2*n-1)*(64^n*B n) := Nat.mul_le_mul_right _ (by
        nlinarith [Nat.mul_le_mul_left (n^4) (show 1 ≤ 2*n-1 by omega)])
      _ = _ := by ring
