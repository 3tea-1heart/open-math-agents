import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1
import Mathlib

/-!
Frobenius on `2η = A + B√d` in the ring of integers of `ℚ(√d)`.

`A` is the trace of `η`, `B` is an integer because `d` is squarefree, and `A² - dB²` is four times
the norm. Modulo an odd prime `p` we get `2 η^p = A + (d/p) B√d`, so `η^p = η` or `η^(p+1)` is the
norm. The discriminant differs from `4d` by the square of an index that `p` does not divide.
-/
-- Credit: the description of the ring of integers (integral elements have integral coordinates when
-- d is not 1 mod 4) and the discriminant computation are adapted from @sobrien032's proof
-- proofs/ClassNumberProblem.class_number_problem.R1.H1.lean on main (which credits @Genbox's board
-- proof of QuadraticAlgebra.discr_rat_of_not_modEq_one). Reduction by @NotAnonymous33.

open NumberField QuadraticAlgebra OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1 in
theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_of_disc_eq_R1_H2_R1.H1 :=
  by
  intro d hd _ _ _ η p hp hodd hpd
  have : Fact p.Prime := ⟨hp⟩
  have hsf : Squarefree d := Fact.out
  have hP := Nat.prime_iff_prime_int.mp hp
  have c2 : IsCoprime (p : ℤ) 2 := (Nat.coprime_two_right.mpr hodd).cast
  let K := QuadraticAlgebra ℚ (d : ℚ) 0
  have tr (x : 𝓞 K) : (Algebra.trace ℤ _ x : ℚ) = 2 * (x : K).re :=
    (Algebra.coe_trace_int x).trans ((quadratic_trace _).trans (by rw [zero_mul, add_zero]))
  have hω : (ω : K) ^ 2 = (d : ℚ) := by ext <;> simp [sq]
  let s : 𝓞 K := ⟨ω, .of_pow two_pos (by rw [hω, Rat.cast_intCast]; exact isIntegral_algebraMap)⟩
  have hsK : (s : K) = ω := rfl
  have hs : s ^ 2 = d := RingOfIntegers.ext (hω.trans (Rat.cast_intCast d))
  let b := Module.finBasisOfFinrankEq ℤ (𝓞 K)
    ((RingOfIntegers.rank _).trans (finrank_eq_two _ _))
  have h3 := Algebra.discr_of_matrix_vecMul (A := ℤ) b (b.toMatrix ![1, s])
  rw [b.toMatrix_map_vecMul, discr_eq_discr] at h3
  have h4 : Algebra.discr ℤ ![1, s] = 2 ^ 2 * d := by
    rw [← @Int.cast_inj ℚ, Algebra.discr_def, Matrix.det_fin_two]
    push_cast [Algebra.traceMatrix_apply, Algebra.traceForm_apply, tr]
    simp +zetaDelta [hsK, re_mul]
    ring
  have h5 := h3.symm.trans h4
  have hm : ¬ (p : ℤ) ∣ (b.toMatrix ![1, s]).det := fun h => by
    refine hP.not_isUnit (hsf p (((c2.mul_left c2).pow_right (n := 2)).dvd_of_dvd_mul_left ?_))
    exact h5 ▸ sq (b.toMatrix ![1, s]).det ▸ (mul_dvd_mul h h).mul_right _
  have hd0 : (d : ZMod p) ≠ 0 := fun h => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h
    rcases hP.dvd_or_dvd (h5 ▸ h.mul_left (2 ^ 2)) with h | h
    exacts [hm (hP.dvd_of_dvd_pow h), hpd h]
  have hJ : jacobiSym (discr K) p = legendreSym p d := by
    have := congrArg (legendreSym p) h5
    rwa [legendreSym.mul, legendreSym.mul, legendreSym.sq_one', legendreSym.sq_one', one_mul,
      one_mul, jacobiSym.legendreSym.to_jacobiSym] at this
    · exact fun h => hP.not_isUnit (c2.isUnit_of_dvd' dvd_rfl
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
    · rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have two (x : 𝓞 K) : ∃ A B : ℤ, 2 * x = A + B * s ∧ A ^ 2 - d * B ^ 2 = 4 * Algebra.norm ℤ x := by
    have hN : (Algebra.norm ℤ x : ℚ) = (x : K).re ^ 2 - d * (x : K).im ^ 2 := by
      refine (Algebra.coe_norm_int x).trans ((det_toLinearMap_eq_norm _).trans ?_)
      rw [norm_def]
      ring
    have hA := tr x
    obtain ⟨B, hB⟩ := rat_int_of_sqfree d.natAbs (Int.squarefree_natAbs.mpr hsf) (2 * (x : K).im)
      (Algebra.trace ℤ _ x ^ 2 - 4 * Algebra.norm ℤ x) (by
        rw [Nat.cast_natAbs, abs_of_nonneg (by omega)]
        push_cast
        rw [hA, hN]
        ring)
    refine ⟨Algebra.trace ℤ _ x, B, RingOfIntegers.ext
      (show 2 * (x : K) = (Algebra.trace ℤ _ x : K) + B * (ω : K) by ext <;> simp +zetaDelta [hA, hB]), ?_⟩
    rw [← @Int.cast_inj ℚ]
    push_cast
    rw [hA, hB, hN]
    ring
  obtain ⟨A, B, h2, hAB⟩ := two η.1
  have fr (a : ℤ) : (p : 𝓞 K) ∣ (a : 𝓞 K) ^ p - a := by
    exact_mod_cast Int.cast_dvd_cast (α := 𝓞 K) _ _ (Int.prime_dvd_pow_self_sub hp a)
  have hE : (p : 𝓞 K) ∣ (d : 𝓞 K) ^ (p / 2) - legendreSym p d := by
    have : (p : ℤ) ∣ d ^ (p / 2) - legendreSym p d := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [legendreSym.eq_pow, sub_self]
    exact_mod_cast Int.cast_dvd_cast (α := 𝓞 K) _ _ this
  have key : (p : 𝓞 K) ∣ 2 * η.1 ^ p - (A + legendreSym p d * B * s) := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (A : 𝓞 K) (B * s)
    have hsp : s ^ p = (d : 𝓞 K) ^ (p / 2) * s := by
      rw [← hs, ← pow_mul, ← pow_succ, Nat.two_mul_div_two_add_one_of_odd hodd]
    rw [← h2, mul_pow, mul_pow, hsp] at hr
    convert dvd_sub (dvd_add (dvd_add (dvd_add (fr A) ((fr B).mul_right (d ^ (p / 2) * s)))
      (hE.mul_right (B * s))) (dvd_mul_right _ (A * (B * s) * r))) ((fr 2).mul_right (η.1 ^ p)) using 1
    push_cast
    linear_combination hr
  have c : IsCoprime (p : 𝓞 K) 2 := by exact_mod_cast c2.intCast
  rw [hJ]
  rcases legendreSym.eq_one_or_neg_one p hd0 with h1 | h1
  · rw [if_pos h1, ← η.dvd_mul_left, mul_sub, ← pow_succ', Nat.sub_add_cancel hp.one_le, mul_one]
    rw [h1, Int.cast_one, one_mul, ← h2, ← mul_sub] at key
    exact c.dvd_of_dvd_mul_left key
  · rw [if_neg (by omega), show 2 * p + 2 = (p + 1) * 2 by ring, pow_mul]
    have : (p : 𝓞 K) ∣ 2 ^ 2 * (η.1 ^ (p + 1) - Algebra.norm ℤ η.1) := by
      convert key.mul_right (2 * η.1) using 1
      have := congrArg (Int.cast : ℤ → 𝓞 K) hAB
      push_cast [h1] at this ⊢
      linear_combination this - (B : 𝓞 K) ^ 2 * hs + ((A : 𝓞 K) - B * s) * h2
    have := (c.pow_right.dvd_of_dvd_mul_left this).trans (sub_dvd_pow_sub_pow _ _ 2)
    rwa [← Int.cast_pow, Int.isUnit_sq (η.isUnit.map _), Int.cast_one] at this
