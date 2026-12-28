import FormalConjectures.Wikipedia.RiemannZetaValues
import Mathlib

/-!
# Dirichlet Eta-Zeta Identity and Mellin Linear-Form Irrationality Reduction for ζ(9)

We unconditionally prove:
1. `riemannZeta 9 = ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 9 : ℝ) : ℂ)` via the Dirichlet series
   representation of `riemannZeta`.
2. The exact Dirichlet eta-zeta relation at `s = 9`:
   `∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 9 = (256 / 255 : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9`.
3. The Dirichlet-Apery linear-form irrationality criterion: existence of arbitrarily small nonzero
   integer linear forms `0 < |q * x - p| < ε` implies `Irrational x`.

This reduces `RiemannZetaValues.irrational_nine` to the Mellin-polylogarithm integral representation
of `η(9)` (`H1`) and arbitrarily small nonzero integer linear forms in that integral (`H2`).
-/

open MeasureTheory Set

namespace OMA.R_RiemannZetaValues_irrational_nine_R2

private lemma summable_zeta9 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 9) := by
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 9)⁻¹) :=
    Real.summable_nat_pow_inv.2 (by decide)
  have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 9)⁻¹) :=
    (summable_nat_add_iff 1).2 h0
  refine h1.congr fun n => ?_
  simp [one_div]

private lemma summable_eta9 :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9) := by
  refine Summable.of_norm ?_
  refine summable_zeta9.congr fun n => ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp [norm_div, abs_of_pos hpos]

private lemma zeta9_even_add_odd :
    (∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 9) +
      (∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 9) =
    ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 9 := by
  have hz := summable_zeta9
  have hev : Summable (fun k : ℕ => (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 9) :=
    hz.comp_injective (i := fun k => 2 * k) (fun _ _ h => by dsimp only at h; omega)
  have hod : Summable (fun k : ℕ => (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 9) :=
    hz.comp_injective (i := fun k => 2 * k + 1) (fun _ _ h => by dsimp only at h; omega)
  exact tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 9) hev hod

private lemma eta9_even_sub_odd :
    (∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 9) +
      -(∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 9) =
    ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9 := by
  have he := summable_eta9
  have hev : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 9) :=
    he.comp_injective (i := fun k => 2 * k) (fun _ _ h => by dsimp only at h; omega)
  have hod : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 9) :=
    he.comp_injective (i := fun k => 2 * k + 1) (fun _ _ h => by dsimp only at h; omega)
  have hsp := tsum_even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9) hev hod
  have h1 : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 9) =
      ∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 9 := by
    refine tsum_congr fun k => ?_
    rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
  have h2 : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 9) =
      -(∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 9) := by
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    rw [pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, neg_div]
  rw [← h1, ← h2]
  exact hsp

private lemma zeta9_odd_eq :
    (∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 9) =
      (1 / 512 : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 9) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h2 : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by push_cast; ring
  rw [h2, mul_pow, show (2 : ℝ) ^ 9 = 512 by norm_num, one_div_mul_one_div]

private lemma zeta9_eq_ratio_mul_eta9 :
    (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 9) =
      (256 / 255 : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9) := by
  have hlin : ∀ a b c d : ℝ, a + b = c → a + -b = d → b = (1 / 512 : ℝ) * c → c = (256 / 255 : ℝ) * d :=
    fun _ _ _ _ h1 h2 h3 => by linarith
  exact hlin _ _ _ _ zeta9_even_add_odd eta9_even_sub_odd zeta9_odd_eq

private lemma riemannZeta_nine_eq_ofReal_tsum :
    riemannZeta 9 = ((∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 9 : ℝ) : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num : (1 : ℝ) < (9 : ℂ).re),
    Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [show (9 : ℂ) = ((9 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
  push_cast
  rfl

private lemma irrational_of_small_int_linear_forms {x : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ p q : ℤ, 0 < |(q : ℝ) * x - (p : ℝ)| ∧ |(q : ℝ) * x - (p : ℝ)| < ε) :
    Irrational x := by
  intro ⟨r, hr⟩
  have hden_pos : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.pos
  obtain ⟨p, q, hpos, hlt⟩ := h (1 / (r.den : ℝ)) (by positivity)
  have hval : (q : ℝ) * x - (p : ℝ) = ((q * r.num - p * (r.den : ℤ) : ℤ) : ℝ) / (r.den : ℝ) := by
    rw [← hr, Rat.cast_def]
    push_cast
    field_simp [hden_pos.ne']
  rw [hval, abs_div, abs_of_pos hden_pos] at hpos hlt
  have hnum_pos : (0 : ℝ) < |((q * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| := by
    rwa [div_pos_iff_of_pos_right hden_pos] at hpos
  have hnum_lt : |((q * r.num - p * (r.den : ℤ) : ℤ) : ℝ)| < 1 :=
    (div_lt_div_iff_of_pos_right hden_pos).mp hlt
  have hint_pos : (0 : ℤ) < |q * r.num - p * (r.den : ℤ)| := by exact_mod_cast hnum_pos
  have hint_lt : |q * r.num - p * (r.den : ℤ)| < 1 := by exact_mod_cast hnum_lt
  omega

/-- Mellin-polylogarithm integral representation of `η(9)` (`8! = 40320`). -/
def H1 : Prop :=
  (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9) =
    (1 / 40320 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 8 / (1 + u)

/-- Existence of arbitrarily small nonzero integer linear forms in the Mellin integral for `η(9)`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ p q : ℤ,
      0 < |(q : ℝ) * ((1 / 40320 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 8 / (1 + u)) - (p : ℝ)| ∧
      |(q : ℝ) * ((1 / 40320 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 8 / (1 + u)) - (p : ℝ)| < ε

theorem main : H1 → H2 → type_of% @RiemannZetaValues.irrational_nine := by
  intro h1 h2
  have hirr_int : Irrational ((1 / 40320 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 8 / (1 + u)) :=
    irrational_of_small_int_linear_forms h2
  have hirr_eta : Irrational (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9) := by
    rwa [h1]
  have hirr_zeta : Irrational (((256 / 255 : ℚ) : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 9)) :=
    hirr_eta.ratCast_mul (by norm_num)
  refine ⟨∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 9, ?_, riemannZeta_nine_eq_ofReal_tsum⟩
  rw [zeta9_eq_ratio_mul_eta9]
  simpa using hirr_zeta

end OMA.R_RiemannZetaValues_irrational_nine_R2
