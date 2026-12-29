import OMAStatements.S_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl
import Mathlib

-- Reduction tcs500-4968-do-nonlinear-binary-codes-have-a-strictl.R1
-- Credit: @TheBeems
-- A sampled upper bound needs a cover of all large lengths.
-- The factor c pays for padding. The smaller relative distance η
-- keeps the sampled distance requirement within the original one.

namespace OMA.R_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl_R1
open OMA.S_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl
open Filter

private theorem bits_nonneg (k : ℕ) : 0 ≤ Real.logb 2 (k : ℝ) := by
  by_cases hz : k = 0
  · simp [hz]
  exact Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hz))

private theorem ambient (n d : ℕ) : A2 n d ≤ 2 ^ n := by
  unfold A2
  apply csSup_le
  · refine ⟨1,{0},by simp,?_,by simp⟩
    simp
  · rintro k ⟨C,_,_,rfl⟩
    simpa [Fintype.card_fun, ZMod.card] using C.card_le_univ

private theorem bits_le (n d : ℕ) : Real.logb 2 (A2 n d : ℝ) ≤ n := by
  by_cases hz : A2 n d = 0
  · simp [hz]
  have pos : 0 < (A2 n d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have h : (A2 n d : ℝ) ≤ (2 : ℝ)^n := by exact_mod_cast ambient n d
  have b : (1:ℝ) < 2 := by norm_num
  calc
    _ ≤ Real.logb 2 ((2 : ℝ)^n) := Real.logb_le_logb_of_le b pos h
    _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one b, mul_one]

def H1 : Prop :=
  ∀ n m d e : ℕ, n ≤ m → e ≤ d → A2Lin n d ≤ A2Lin m e

def H2 : Prop :=
  ∃ δ η c a b : ℝ, 0 < δ ∧ δ < 1/2 ∧ 0 < η ∧ 1 < c ∧ η*c ≤ δ ∧
    0 ≤ a ∧ a*c < b ∧
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ b*n ≤ Real.logb 2 (A2 n ⌊δ * (n : ℝ)⌋₊ : ℝ)) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ m : ℕ, n ≤ m ∧ (m : ℝ) ≤ c*n ∧
      Real.logb 2 (A2Lin m ⌊η * (m : ℝ)⌋₊ : ℝ) ≤ a*m

theorem main : H1 → H2 → type_of% @OMA.S_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl.main := by
  rintro pad ⟨δ,η,c,a,b,hδ,half,hη,_,slack,ha,gap,high,N,cover⟩
  refine ⟨δ,hδ,half,?_⟩
  have lo : b ≤ R2 δ := by
    unfold R2
    refine le_limsup_of_le ?_ ?_
    · refine ⟨1,?_⟩
      change ∀ᶠ n : ℕ in atTop, Real.logb 2 (A2 n ⌊δ * (n : ℝ)⌋₊ : ℝ) / n ≤ 1
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact (div_le_iff₀ hp).mpr (by rw [one_mul]; exact bits_le _ _)
    · intro z hz
      obtain ⟨K,hK⟩ := eventually_atTop.1 hz
      obtain ⟨n,hn,g⟩ := high (K+1)
      have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact ((le_div_iff₀ hp).mpr g).trans (hK n (by omega))
  have hi : R2Lin δ ≤ a*c := by
    unfold R2Lin
    refine limsup_le_of_le ?_ ?_
    · apply isCoboundedUnder_le_of_le _ (x := (0:ℝ))
      intro n
      exact div_nonneg (bits_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [eventually_ge_atTop (N+1)] with n hn
      obtain ⟨m,nm,mc,est⟩ := cover n (by omega)
      have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have dist : η * (m : ℝ) ≤ δ * n := by
        calc
          _ ≤ η * (c*n) := mul_le_mul_of_nonneg_left mc hη.le
          _ = η*c*n := (mul_assoc _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right slack hp.le
      have bound := pad n m _ _ nm (Nat.floor_mono dist)
      apply (div_le_iff₀ hp).mpr
      by_cases hz : A2Lin n ⌊δ * (n : ℝ)⌋₊ = 0
      · rw [hz, Nat.cast_zero, Real.logb_zero]
        exact le_trans (bits_nonneg _) (est.trans
          ((mul_le_mul_of_nonneg_left mc ha).trans_eq (mul_assoc _ _ _).symm))
      have pos : 0 < (A2Lin n ⌊δ * (n : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hz
      calc
        _ ≤ Real.logb 2 (A2Lin m ⌊η * (m : ℝ)⌋₊ : ℝ) :=
          Real.logb_le_logb_of_le (by norm_num) pos (by exact_mod_cast bound)
        _ ≤ a*m := est
        _ ≤ a*(c*n) := mul_le_mul_of_nonneg_left mc ha
        _ = _ := (mul_assoc _ _ _).symm
  exact lt_of_le_of_lt hi (lt_of_lt_of_le gap lo)

end OMA.R_tcs500_4968_do_nonlinear_binary_codes_have_a_strictl_R1
