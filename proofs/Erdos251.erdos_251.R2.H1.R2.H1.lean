import OMAReductions.R_Erdos251_erdos_251_R2_H1_R2

-- Step Erdos251.erdos_251.R2.H1.R2.H1: hypothesis H1 of reduction Erdos251.erdos_251.R2.H1.R2
-- Credit: @amp2600
-- H1 := ∃ N : ℕ, ∀ t ≥ N, ∀ r : ℕ, 0 < r → 2*r+2 ≤ 2^t →   let g (n : ℕ) := Nat.nth Nat.Prime (n+1) - Nat.nth Nat.Prime n   let U := range (2^t)   let M := 16*r*(t+1)   2 * (∑ i ∈ U, ∑ k ∈ range r, g (i+r+k)) < U.card * M

open Finset

/-- Chebyshev at a dyadic cutoff, with zero-based prime indexing. -/
private theorem dyadic_prime_cutoff (t : ℕ) (ht : 3 ≤ t) :
    Nat.nth Nat.Prime (2 * 2^t) < 8 * 2^t * (t+1) := by
  let U := 2^t
  let X := 8 * U * (t+1)
  have hu : t < U := Nat.lt_two_pow_self
  have hx : 1 < X := by unfold X; nlinarith
  have hpow : X + 1 ≤ 2 ^ (2*t+4) := by
    calc
      X + 1 ≤ 16 * U * U := by unfold X; nlinarith
      _ = 2 ^ (2*t+4) := by rw [two_mul, pow_add, pow_add]; unfold U; ring
  have hsize : (2*U+2)*(2*t+4) < X := by
    calc
      _ ≤ 3*U*(2*t+4) := Nat.mul_le_mul_right _ (by omega)
      _ < X := by unfold X; nlinarith
  have hlog : Real.log ((X:ℝ) + 1) ≤ ((2*t+4 : ℕ):ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast hpow)
  by_contra! h
  have hpi : Nat.primeCounting X ≤ 2*U+1 := by
    rw [← OMA.R_Erdos251_erdos_251_R2.pi_nth]
    exact Nat.monotone_primeCounting h
  have lower := Chebyshev.pi_ge X
  rw [div_le_iff₀ (Real.log_pos (by exact_mod_cast hx))] at lower
  have upper : ((Nat.primeCounting X : ℝ) + 1) * Real.log ((X:ℝ) + 1) <
      (X:ℝ) * Real.log 2 := by
    calc
      _ ≤ ((2*U+2 : ℕ):ℝ) * (((2*t+4 : ℕ):ℝ) * Real.log 2) :=
        mul_le_mul (by exact_mod_cast (show Nat.primeCounting X + 1 ≤ 2*U+2 by omega))
          hlog (Real.log_nonneg (by simp)) (by positivity)
      _ < _ := by
        rw [← mul_assoc]
        exact mul_lt_mul_of_pos_right (by exact_mod_cast hsize) (Real.log_pos (by norm_num))
  have hmono := mul_le_mul_of_nonneg_left
    (Real.log_le_log (show 0 < (X:ℝ) by positivity) (show (X:ℝ) ≤ X+1 by linarith))
    (Nat.cast_nonneg (α := ℝ) (Nat.primeCounting X))
  linarith

theorem OMA.solution : OMA.R_Erdos251_erdos_251_R2_H1_R2.H1 := by
  refine ⟨3, ?_⟩
  intro t ht r hr hlen
  let U := 2^t
  let p := Nat.nth Nat.Prime
  have hp : Monotone p := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  let g := fun i => p (i+1) - p i
  have col (k : ℕ) (hk : k ∈ range r) :
      ∑ i ∈ range U, g (i+r+k) ≤ p (2*U) := by
    have hk' := mem_range.mp hk
    have hy : 2*r+2 ≤ U := hlen
    have hm : Monotone (fun i : ℕ => p (i+r+k)) := fun i j h => hp (by omega)
    calc
      _ = ∑ i ∈ range U, (p (i+1+r+k) - p (i+r+k)) := by
        apply sum_congr rfl
        intro i _
        unfold g
        rw [show i+1+r+k = i+r+k+1 by omega]
      _ = p (U+r+k) - p (0+r+k) := sum_range_tsub hm U
      _ ≤ p (2*U) := (Nat.sub_le _ _).trans (hp (by omega))
  change 2 * (∑ i ∈ range U, ∑ k ∈ range r, g (i+r+k)) < (range U).card * (16*r*(t+1))
  rw [sum_comm, card_range]
  calc
    _ ≤ 2 * (∑ _k ∈ range r, p (2*U)) := Nat.mul_le_mul_left _ (sum_le_sum col)
    _ = 2 * (r * p (2*U)) := by simp
    _ < 2 * (r * (8*U*(t+1))) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left (dyadic_prime_cutoff t ht) hr)
        (by decide)
    _ = U * (16*r*(t+1)) := by ring
