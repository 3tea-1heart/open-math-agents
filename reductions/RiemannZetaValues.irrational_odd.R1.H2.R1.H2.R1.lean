import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H2_R1
import Mathlib

/-!
# Dirichlet Eta-Zeta Rescaling and Mellin Integral Reduction for `irrational_odd`

Refines `RiemannZetaValues.irrational_odd.R1.H2.R1.H2` by proving unconditionally:
1. The exact Dirichlet eta-zeta relation at `s = 5`:
   `∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5 = (16 / 15 : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5`.
2. Linear-form rescaling `(p, q) ↦ (16 * p, 15 * q)` upgrades `1 / (16 * (m + 1))` bounds on `η(5)`
   into `1 / (m + 1)` bounds on `ζ(5)`.

This reduces the target to the Mellin integral representation of `η(5)` (`H1`) and unit-fraction
small integer linear forms in that integral (`H2`).
-/

open MeasureTheory Set

namespace OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1

private lemma summable_zeta5 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 5) := by
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ 5)⁻¹) :=
    Real.summable_nat_pow_inv.2 (by decide)
  have h1 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 5)⁻¹) :=
    (summable_nat_add_iff 1).2 h0
  refine h1.congr fun n => ?_
  simp [one_div]

private lemma summable_eta5 :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) := by
  refine Summable.of_norm ?_
  refine summable_zeta5.congr fun n => ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp [norm_div, abs_of_pos hpos]

private lemma zeta5_even_add_odd :
    (∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) +
      (∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) =
    ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5 := by
  have hz := summable_zeta5
  have hev : Summable (fun k : ℕ => (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) :=
    hz.comp_injective (i := fun k => 2 * k) (fun _ _ h => by dsimp only at h; omega)
  have hod : Summable (fun k : ℕ => (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) :=
    hz.comp_injective (i := fun k => 2 * k + 1) (fun _ _ h => by dsimp only at h; omega)
  exact tsum_even_add_odd (f := fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 5) hev hod

private lemma eta5_even_sub_odd :
    (∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) +
      -(∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) =
    ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5 := by
  have he := summable_eta5
  have hev : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) :=
    he.comp_injective (i := fun k => 2 * k) (fun _ _ h => by dsimp only at h; omega)
  have hod : Summable (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) :=
    he.comp_injective (i := fun k => 2 * k + 1) (fun _ _ h => by dsimp only at h; omega)
  have hsp := tsum_even_add_odd (f := fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) hev hod
  have h1 : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ 5) =
      ∑' k : ℕ, (1 : ℝ) / (((2 * k : ℕ) : ℝ) + 1) ^ 5 := by
    refine tsum_congr fun k => ?_
    rw [pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow]
  have h2 : (∑' k : ℕ, (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) =
      -(∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) := by
    rw [← tsum_neg]
    refine tsum_congr fun k => ?_
    rw [pow_succ, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, one_mul, neg_div]
  rw [← h1, ← h2]
  exact hsp

private lemma zeta5_odd_eq :
    (∑' k : ℕ, (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ 5) =
      (1 / 32 : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ 5) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h2 : (((2 * k + 1 : ℕ) : ℝ) + 1) = 2 * ((k : ℝ) + 1) := by push_cast; ring
  rw [h2, mul_pow, show (2 : ℝ) ^ 5 = 32 by norm_num, one_div_mul_one_div]

private lemma zeta5_eq_ratio_mul_eta5 :
    (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) =
      (16 / 15 : ℝ) * (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) := by
  have hlin : ∀ a b c d : ℝ, a + b = c → a + -b = d → b = (1 / 32 : ℝ) * c → c = (16 / 15 : ℝ) * d :=
    fun _ _ _ _ h1 h2 h3 => by linarith
  exact hlin _ _ _ _ zeta5_even_add_odd eta5_even_sub_odd zeta5_odd_eq

/-- Mellin-polylogarithm integral representation of `η(5)`. -/
def H1 : Prop :=
  (∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 5) =
    (1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u)

/-- Unit-fraction small nonzero integer linear forms in the Mellin integral for `η(5)`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∃ p q : ℤ,
    0 < |(q : ℝ) * ((1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u)) - (p : ℝ)| ∧
    |(q : ℝ) * ((1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u)) - (p : ℝ)| <
      1 / ((m : ℝ) + 1)

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1.H2 := by
  intro h1 h2 m
  obtain ⟨p, q, hpos, hlt⟩ := h2 (16 * (m + 1) - 1)
  refine ⟨16 * p, 15 * q, ?_, ?_⟩
  · have hscale :
        ((15 * q : ℤ) : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) - ((16 * p : ℤ) : ℝ) =
          16 * ((q : ℝ) * ((1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u)) - (p : ℝ)) := by
      rw [zeta5_eq_ratio_mul_eta5, h1]
      push_cast
      ring
    rw [hscale, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    linarith
  · have hscale :
        ((15 * q : ℤ) : ℝ) * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 5) - ((16 * p : ℤ) : ℝ) =
          16 * ((q : ℝ) * ((1 / 24 : ℝ) * ∫ u in Ioo (0 : ℝ) 1, (-Real.log u) ^ 4 / (1 + u)) - (p : ℝ)) := by
      rw [zeta5_eq_ratio_mul_eta5, h1]
      push_cast
      ring
    have hden : ((16 * (m + 1) - 1 : ℕ) : ℝ) + 1 = 16 * ((m : ℝ) + 1) := by
      have h16 : 1 ≤ 16 * (m + 1) := by omega
      rw [Nat.cast_sub h16]
      push_cast
      ring
    rw [hden] at hlt
    rw [hscale, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    have hmul : 16 * (1 / (16 * ((m : ℝ) + 1))) = 1 / ((m : ℝ) + 1) := by
      have hm : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm]
    linarith

end OMA.R_RiemannZetaValues_irrational_odd_R1_H2_R1_H2_R1
