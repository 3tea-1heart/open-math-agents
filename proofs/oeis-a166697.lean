import OMAStatements.S_oeis_a166697
import Mathlib

open OMA.S_oeis_a166697
open PowerSeries

namespace Pa166697

theorem nC (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : PowerSeries ℚ) = C (OfNat.ofNat n : ℚ) :=
  (map_ofNat C n).symm

theorem cXd (F : PowerSeries ℚ) (k : ℕ) : coeff k (X * d⁄dX ℚ F) = coeff k F * k := by
  rcases k with _ | k
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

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
  obtain ⟨S, hS, hS0⟩ := sqrt_exists ((1 - (1 - 14 * X + 27 * X ^ 2 - 14 * X ^ 3 + X ^ 4)) * C (1 / 4)) (by simp)
  have hd : X ∣ (1 - 3 * X + X ^ 2 - S) := by simp [X_dvd_iff, hS0]
  obtain ⟨B, hB⟩ := hd
  have hW : constantCoeff (4 * (1 - X) : PowerSeries ℚ) ≠ 0 := by simp [nC]
  have hinv := PowerSeries.mul_inv_cancel (4 * (1 - X) : PowerSeries ℚ) hW
  refine ⟨S, B * (4 * (1 - X))⁻¹, ?_, hS0, ?_⟩
  · linear_combination hS - (1 - (1 - 14 * X + 27 * X ^ 2 - 14 * X ^ 3 + X ^ 4)) * h4
  · linear_combination (X * B) * hinv - hB

theorem ode (S0 A : PowerSeries ℚ) (h : IsGF S0 A) : (X - 15 * X ^ 2 + 41 * X ^ 3 - 41 * X ^ 4 + 15 * X ^ 5 - X ^ 6) * d⁄dX ℚ A + (1 - 9 * X + 21 * X ^ 2 - 20 * X ^ 3 + 6 * X ^ 4) * A = 1 - X + X ^ 3 - X ^ 4 := by
  -- Differentiate both identities. Eliminate S' with S² = D, then S using the second identity.
  obtain ⟨hs, _, ha⟩ := h
  have ds := congrArg (d⁄dX ℚ) hs
  have da := congrArg (d⁄dX ℚ) ha
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at ds da
  apply mul_left_cancel₀ (show (8 : PowerSeries ℚ) ≠ 0 by
    intro h; simpa [nC] using congrArg constantCoeff h)
  linear_combination 2 * (1 - 14 * X + 27 * X ^ 2 - 14 * X ^ 3 + X ^ 4) * da -
    S0 * ds + (2 * d⁄dX ℚ S0) * hs - (-14 + 54 * X - 42 * X ^ 2 + 4 * X ^ 3) * ha

end Pa166697

theorem OMA.solution : type_of% @OMA.S_oeis_a166697.main := by
  refine ⟨Pa166697.exists_gf, fun S0 A h n hn => ?_⟩
  have e := congrArg (coeff n) (Pa166697.ode S0 A h)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
  simp only [Nat.reduceSubDiff]
  simp only [Pa166697.nC, sub_mul, add_mul, neg_mul, pow_succ, pow_zero, one_mul, mul_assoc, map_add,
    map_sub, map_neg, coeff_C_mul, Pa166697.cXd, coeff_succ_X_mul, coeff_derivative, coeff_X,
    coeff_one] at e
  simp at e
  push_cast at e ⊢
  linarith
