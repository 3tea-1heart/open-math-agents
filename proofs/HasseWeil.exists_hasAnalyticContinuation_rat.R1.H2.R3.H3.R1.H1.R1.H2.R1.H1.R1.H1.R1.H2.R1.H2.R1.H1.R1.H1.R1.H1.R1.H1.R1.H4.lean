import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The fibre of a prime norm in a quadratic field

An ideal of prime norm contains that rational prime and is maximal.
Thus at an inert prime the fibre is empty, and at a split prime it
consists precisely of the two prime factors.
-/

open Ideal (absNorm span)
open scoped Classical NumberField

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro K _ _ hdeg ψ p hp D s
  have maximal {I : Ideal (𝓞 K)} (hi : absNorm I = p) : I.IsMaximal := by
    have h : I.IsPrime := Ideal.isPrime_of_irreducible_absNorm (by
      rw [hi, Nat.irreducible_iff_prime, ← Nat.prime_iff]
      exact hp)
    refine h.isMaximal fun he => hp.ne_zero ?_
    exact hi.symm.trans (Ideal.absNorm_eq_zero_iff.mpr he)
  have above {I : Ideal (𝓞 K)} (hi : absNorm I = p) : D ≤ I := by
    change span {(p : 𝓞 K)} ≤ I
    rw [Ideal.span_singleton_le_iff_mem, ← hi]
    exact I.absNorm_mem
  constructor
  · intro h
    have hD : absNorm D = p * p := by
      change absNorm (span {(p : 𝓞 K)}) = p * p
      rw [Ideal.absNorm_span_natCast, NumberField.RingOfIntegers.rank, hdeg, pow_two]
    have hne : absNorm D ≠ 0 := by rw [hD]; exact mul_ne_zero hp.ne_zero hp.ne_zero
    have hm := h.isMaximal (Ideal.absNorm_eq_zero_iff.not.mp hne)
    have hemp : {I : Ideal (𝓞 K) | absNorm I = p} = ∅ := by
      ext I
      simp only [Set.mem_setOf_eq, Set.notMem_empty, iff_false]
      intro hi
      have he := hm.eq_of_le (maximal hi).ne_top (above hi)
      have hpp := hD.symm.trans ((congrArg absNorm he).trans hi)
      exact hp.ne_one (mul_left_cancel₀ hp.ne_zero (hpp.trans (mul_one p).symm))
    dsimp only [s]
    rw [hemp, finsum_mem_empty]
  · intro A B hne ha hb hab
    have hpair : {I : Ideal (𝓞 K) | absNorm I = p} = {A, B} := by
      ext I
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hi
        have hm := maximal hi
        have h := above hi
        rw [← hab] at h
        rcases hm.isPrime.mul_le.mp h with h₁ | h₂
        · exact Or.inl ((maximal ha).eq_of_le hm.ne_top h₁).symm
        · exact Or.inr ((maximal hb).eq_of_le hm.ne_top h₂).symm
      · rintro (rfl | rfl)
        · exact ha
        · exact hb
    dsimp only [s]
    rw [hpair, finsum_mem_pair hne]
