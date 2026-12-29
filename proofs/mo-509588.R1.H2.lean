import OMAReductions.R_mo_509588_R1
import Mathlib

-- Credit: @bigdegenenergy

open Nat Finset

theorem OMA.solution : OMA.R_mo_509588_R1.H2 := by
  intro k m hm P hl hu
  have h := primeFactors_mono hu (pow_ne_zero _ (primorial_ne_zero _))
  rw [primeFactors_pow P hm.ne'] at h
  rw [Subset.antisymm h (primeFactors_mono hl hm.ne')]
  change (primorial _).primeFactors = _
  rw [primeFactors_primorial]
  ext p
  simp only [mem_primesLE, mem_image, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨le, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, nth_count hp⟩
    rwa [← nth_le_nth infinite_setOfPred_prime, nth_count hp]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨nth_monotone infinite_setOfPred_prime hi, prime_nth_prime i⟩
