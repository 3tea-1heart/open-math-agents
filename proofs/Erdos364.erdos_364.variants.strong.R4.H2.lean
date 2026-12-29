import OMAReductions.R_Erdos364_erdos_364_variants_strong_R4
import Mathlib

-- Step Erdos364.erdos_364.variants.strong.R4.H2
-- Credit: @SultanovIlnur
-- Squares are powerful, so the powerful numbers form an infinite set and Nat.nth enumerates
-- them strictly monotonically; 0 and 1 are powerful, so they are the first two terms.

theorem OMA.solution : OMA.R_Erdos364_erdos_364_variants_strong_R4.H2 := by
  have hpow : ∀ n : ℕ, Nat.Powerful (n ^ 2) := by
    intro n p hp
    have hpn : p ∣ n :=
      (Nat.prime_of_mem_primeFactors hp).dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors hp)
    exact pow_dvd_pow_of_dvd hpn 2
  have hinf : (Set.ofPred Nat.Powerful).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => n ^ 2) ?_ ?_
    · intro a b h
      exact Nat.pow_left_injective (by norm_num) h
    · intro n
      exact hpow n
  refine ⟨Nat.nth_zero_of_zero (Nat.Full.zero_right 2), ?_, Nat.nth_strictMono hinf,
    Nat.nth_mem_of_infinite hinf⟩
  have hc : Nat.count Nat.Powerful 1 = 1 := by
    rw [Nat.count_succ, Nat.count_zero]
    simp [Nat.Full.zero_right]
  have h1 := Nat.nth_count (p := Nat.Powerful) (n := 1) (Nat.Full.one_right 2)
  rwa [hc] at h1
