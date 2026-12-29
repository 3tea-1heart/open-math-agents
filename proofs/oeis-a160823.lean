import OMAStatements.S_oeis_a160823
import Mathlib

open OMA.S_oeis_a160823
open PowerSeries

namespace Pa160823

theorem nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

theorem cXd (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

theorem two_ne : (2 : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at this
  norm_num at this

noncomputable def cat : PowerSeries ℚ := map (Nat.castRingHom ℚ) catalanSeries

theorem cat_eq : cat ^ 2 * X + 1 = cat := by
  have := congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one
  simpa [cat] using this

theorem h4 : (4 : PowerSeries ℚ) * C (1 / 4) = 1 := by
  rw [nC, ← map_mul]; norm_num

theorem sqrt_exists (u : PowerSeries ℚ) (hu : constantCoeff u = 0) :
    ∃ S : PowerSeries ℚ, S ^ 2 = 1 - 4 * u ∧ constantCoeff S = 1 := by
  have ha := HasSubst.of_constantCoeff_zero' hu
  have hc := congrArg (substAlgHom ha) cat_eq
  rw [map_add, map_mul, map_pow, map_one, substAlgHom_X] at hc
  refine ⟨1 - 2 * u * substAlgHom ha cat, ?_, ?_⟩
  · linear_combination (4 * u) * hc
  · simp [hu]

theorem exists_gf : ∃ S A, IsGF S A := by
  obtain ⟨S, hS, hS0⟩ := sqrt_exists ((1 - (1 - 2 * X - 5 * X ^ 2 + 6 * X ^ 3 + X ^ 4)) * C (1 / 4)) (by simp)
  have hS' : S ^ 2 = 1 - 2 * X - 5 * X ^ 2 + 6 * X ^ 3 + X ^ 4 := by linear_combination hS - (1 - (1 - 2 * X - 5 * X ^ 2 + 6 * X ^ 3 + X ^ 4)) * h4
  have h1 := congrArg (coeff 1) hS'
  rw [pow_two, coeff_mul] at h1
  simp [Finset.Nat.antidiagonal_succ, hS0, coeff_X, coeff_one, nC, coeff_C_mul, coeff_X_pow] at h1
  have hd : X ^ 2 ∣ (1 - X - X ^ 2 - S) := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m
    · simp [hS0]
    · simp [coeff_X, coeff_one]
      linarith
  obtain ⟨B, hB⟩ := hd
  have hW : constantCoeff (2 * (1 - X) : PowerSeries ℚ) ≠ 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, constantCoeff_X, constantCoeff_one,
      map_ofNat]
    norm_num
  have hinv := PowerSeries.mul_inv_cancel (2 * (1 - X) : PowerSeries ℚ) hW
  refine ⟨S, B * (2 * (1 - X))⁻¹, hS', hS0, ?_⟩
  linear_combination (X ^ 2 * B) * hinv - hB

theorem ode (S0 A : PowerSeries ℚ) (h : IsGF S0 A) : (X - 3 * X ^ 2 - 3 * X ^ 3 + 11 * X ^ 4 - 5 * X ^ 5 - X ^ 6) * d⁄dX ℚ A + (2 - 6 * X + 13 * X ^ 3 - 9 * X ^ 4 - X ^ 5) * A = 2 - 3 * X + 3 * X ^ 2 - X ^ 3 := by
  -- Differentiate both identities. Eliminate S' with S² = D, then S using the second identity.
  obtain ⟨hs, _, ha⟩ := h
  have ds := congrArg (d⁄dX ℚ) hs
  have da := congrArg (d⁄dX ℚ) ha
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at ds da
  apply mul_left_cancel₀ (show (4 * X : PowerSeries ℚ) ≠ 0 by
    exact mul_ne_zero (by intro h; simpa [nC] using congrArg constantCoeff h) X_ne_zero)
  linear_combination 2 * (1 - 2 * X - 5 * X ^ 2 + 6 * X ^ 3 + X ^ 4) * da -
    S0 * ds + (2 * d⁄dX ℚ S0) * hs - (-2 - 10 * X + 18 * X ^ 2 + 4 * X ^ 3) * ha

end Pa160823

theorem OMA.solution : type_of% @OMA.S_oeis_a160823.main := by
  refine ⟨Pa160823.exists_gf, fun S0 A h n hn => ?_⟩
  have e := congrArg (coeff n) (Pa160823.ode S0 A h)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp only [Nat.reduceSubDiff]
  simp only [Pa160823.nC, sub_mul, add_mul, neg_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add,
    map_sub, map_neg, coeff_C_mul, Pa160823.cXd, coeff_succ_X_mul, coeff_derivative, coeff_X,
    coeff_one] at e
  simp at e
  push_cast at e ⊢
  linarith
