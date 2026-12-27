import OMAStatements.S_oeis_a026027
import Mathlib
open PowerSeries OMA.S_oeis_a026027

noncomputable abbrev D := d⁄dX ℚ

private lemma radical_derivative (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a026027.main := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← subst_pow u, pow_two, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, subst_add u, subst_X u, ← coe_substAlgHom u, map_one]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold a
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  have ha := (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [← map_ofNat C])).1 e.symm
  rw [add_comm _ (_ * S)] at ha
  have h := radical_derivative S _ _ (sub_eq_of_eq_add ha)
  have q : (52*X^2 + 52*X^3 - 1624*X^4 + 2336*X^5)*D (D A) +
      (-256*X - 4760*X^2 + 33000*X^3 - 42032*X^4)*D A +
      (240 + 25136*X - 166992*X^2 + 210672*X^3)*A = 4032*X^12 := by
    apply mul_left_cancel₀ (show (X^4 - 7*X^5 + 16*X^6 - 13*X^7 + 2*X^8 : ℚ⟦X⟧) ≠ 0 from
      fun hz => by simpa [← map_ofNat C] using congrArg (coeff 4) hz)
    have h2 := congrArg D h
    simp [s, R, ← map_ofNat C] at h h2
    simp only [map_ofNat] at h h2
    linear_combination (-13 * X - 65 * X ^ 2 + 146 * X ^ 3) * h2 + (64 + 1420 * X - 2700 * X ^ 2) * h
  have c := congrArg (coeff (k + 15)) q
  simp [add_mul, sub_mul, mul_assoc, ← map_ofNat C, coeff_X_pow_mul', coeff_derivative] at c ⊢
  linear_combination 1 / 4 * c
