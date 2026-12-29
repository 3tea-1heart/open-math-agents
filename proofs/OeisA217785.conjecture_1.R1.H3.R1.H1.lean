import OMAReductions.R_OeisA217785_conjecture_1_R1_H3_R1

/-!
# Signed evaluation of an integral factor
The value of a factor is a power of `n + 1` times its value at `(n + 2) / (n + 1)`.
Coprimality assigns each prime power of the product to one factor, and the sign is
that of the leading coefficient because no root lies beyond `(n + 2) / (n + 1)`.
-/

-- Credit: @huynd2210
-- Source: the parent reduction, for the leading-coefficient Bezout identity
-- and the reduction of the scaled evaluation modulo a leading factor.

section

open Polynomial OeisA217785 OMA.R_OeisA217785_conjecture_1_R1

private theorem scaled {K : Type} [Field K] [CharZero K] (n : ℕ) (A : ℤ[X]) :
    ((eval ((n:ℤ)+2) (A.scaleRoots ((n:ℤ)+1)) : ℤ) : K) =
      ((n:K)+1)^A.natDegree * aeval (((n:K)+2)/((n:K)+1)) A := by
  have h := scaleRoots_eval₂_mul (p := A) (algebraMap ℤ K) (((n:K)+2)/((n:K)+1)) ((n:ℤ)+1)
  have e : algebraMap ℤ K ((n:ℤ)+1) * (((n:K)+2)/((n:K)+1)) = algebraMap ℤ K ((n:ℤ)+2) := by
    simp [mul_div_cancel₀ _ (Nat.cast_add_one_ne_zero (R := K) n)]
  rw [e, eval₂_at_apply] at h
  simpa [aeval_def] using h

private theorem product (n : ℕ) :
    eval ((n:ℤ)+2) ((polyS n).scaleRoots ((n:ℤ)+1)) = ((n:ℤ)+1)^(n+2) := by
  apply Int.cast_injective (α := ℂ)
  have h := congrArg ((1 - ((n:ℂ)+2)/((n:ℂ)+1)) * ·) (one_sub_mul_sum (((n:ℂ)+2)/((n:ℂ)+1)) n)
  have hx : 1 - ((n:ℂ)+2)/((n:ℂ)+1) = -((n:ℂ)+1)⁻¹ := by
    have := Nat.cast_add_one_ne_zero (R := ℂ) n
    field_simp
    ring
  rw [mul_sub, mul_neg_geom_sum, hx] at h
  rw [scaled, natDegree_polyS, aeval_polyS, Int.cast_pow, Int.cast_add, Int.cast_natCast,
    Int.cast_one, pow_add]
  congr 1
  have := Nat.cast_add_one_ne_zero (R := ℂ) n
  field_simp at h
  linear_combination h

private theorem sign_value (n : ℕ) (A : ℤ[X]) (hA : A.leadingCoeff ≠ 0) (hd : A ∣ polyS n) :
    0 < A.leadingCoeff * eval ((n:ℤ)+2) (A.scaleRoots ((n:ℤ)+1)) := by
  have h := zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
    (P := (C A.leadingCoeff * A).map (algebraMap ℤ ℝ)) (x := ((n:ℝ)+2)/((n:ℝ)+1)) (fun y hy => by
      by_contra! hle
      have hy0 : 0 < y := lt_of_lt_of_le (by positivity) hle
      have hs : 0 < aeval y (polyS n) := by
        simp [polyS]
        positivity
      refine hs.ne' (aeval_eq_zero_of_dvd_aeval_eq_zero hd ?_)
      rw [IsRoot, eval_map_algebraMap] at hy
      simpa [hA] using hy) (by
    rw [leadingCoeff_map_of_injective (algebraMap ℤ ℝ).injective_int, leadingCoeff_mul,
      leadingCoeff_C, map_mul]
    exact mul_self_nonneg _)
  rw [eval_map_algebraMap, map_mul, aeval_C] at h
  have : (0:ℝ) < A.leadingCoeff * eval ((n:ℤ)+2) (A.scaleRoots ((n:ℤ)+1)) := by
    rw [scaled, mul_left_comm]
    exact mul_pos (by positivity) h
  exact_mod_cast this

private theorem cop (n : ℕ) (A : ℤ[X]) (b : ℤ) (hc : IsCoprime A.leadingCoeff b)
    (hb : b ∣ (n:ℤ)+1) : IsCoprime (eval ((n:ℤ)+2) (A.scaleRoots ((n:ℤ)+1))) b := by
  have h : (n:ℤ)+1 ∣ eval ((n:ℤ)+2) (A.scaleRoots ((n:ℤ)+1)) -
      A.leadingCoeff * ((n:ℤ)+2)^A.natDegree := by
    rw [eval_eq_sum_range, natDegree_scaleRoots, Finset.sum_range_succ, coeff_scaleRoots_natDegree,
      add_sub_cancel_right]
    refine Finset.dvd_sum fun i hi => ?_
    rw [coeff_scaleRoots]
    exact ((dvd_pow_self _ (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi))).mul_left _).mul_right _
  obtain ⟨k, hk⟩ := hb.trans h
  rw [sub_eq_iff_eq_add'.mp hk]
  refine (hc.mul_left (IsCoprime.pow_left ?_)).add_mul_left_left k
  exact IsCoprime.of_isCoprime_of_dvd_right ⟨1, -1, by ring⟩ hb

theorem OMA.solution : OMA.R_OeisA217785_conjecture_1_R1_H3_R1.H1 := by
  intro n hn A ⟨B, hB⟩
  have he := hB.symm
  have hl : A.leadingCoeff * B.leadingCoeff = (n:ℤ)+1 := by
    rw [← leadingCoeff_mul, he, leadingCoeff, natDegree_polyS, coeff_polyS, if_pos le_rfl]
  have hc : IsCoprime A.leadingCoeff B.leadingCoeff := by
    have h := congrArg (fun f : ℤ[X] => f.reverse.coeff 1) he
    simp only [reverse_mul_of_domain, mul_coeff_one, coeff_zero_reverse, coeff_one_reverse] at h
    rw [nextCoeff_of_natDegree_pos (p := polyS n) (by rwa [natDegree_polyS]), natDegree_polyS,
      coeff_polyS, if_pos (Nat.sub_le n 1), Nat.cast_pred hn, sub_add_cancel] at h
    exact ⟨B.leadingCoeff - B.nextCoeff, -A.nextCoeff, by linear_combination hl - h⟩
  have hg := product n
  rw [← he, mul_scaleRoots_of_noZeroDivisors, eval_mul] at hg
  replace hg := hg.trans (show _ = A.leadingCoeff^(n+2) * B.leadingCoeff^(n+2) by rw [← mul_pow, hl])
  have hs := sign_value n A (left_ne_zero_of_mul (b := B.leadingCoeff) (by rw [hl]; positivity))
    ⟨B, hB⟩
  have key := associated_of_dvd_dvd
    ((cop n A _ hc (Dvd.intro_left _ hl)).pow_right.dvd_of_dvd_mul_right (Dvd.intro _ hg))
    ((cop n B _ hc.symm (Dvd.intro _ hl)).symm.pow_left.dvd_of_dvd_mul_right
      (hg ▸ dvd_mul_right _ _))
  rw [Int.associated_iff, ← abs_eq_abs, abs_pow] at key
  rw [Int.natCast_natAbs]
  refine mul_left_cancel₀ (left_ne_zero_of_mul hs.ne') ?_
  rw [← abs_of_pos hs, abs_mul, key, ← mul_assoc, ← abs_mul_abs_self A.leadingCoeff]
  ring

end
