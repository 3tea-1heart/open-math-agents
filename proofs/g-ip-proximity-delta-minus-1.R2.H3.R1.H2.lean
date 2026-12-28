import OMAReductions.R_g_ip_proximity_delta_minus_1_R2_H3_R1
import Mathlib

-- Proof of g-ip-proximity-delta-minus-1.R2.H3.R1.H2 (planar kernel case s = r + 2)
-- Adapted from the merged planar-kernel framework in proofs/g-ip-proximity-delta-minus-1.R1.H1.lean
-- (Credit: @longvvy and @Qwert-ly).

namespace OMA.IPProximityR2H3R1H2

open OMA.S_g_ip_proximity_delta_minus_1
open Matrix

/-! ### Part 1: Scaled 2-Point Covering Lemma -/

private lemma le_ceil_iff_lt_add_one {w : ℤ} {r : ℝ} :
    w ≤ ⌈r⌉ ↔ (w : ℝ) < r + 1 := by
  constructor
  · intro h
    have h1 : (⌈r⌉ : ℝ) < r + 1 := Int.ceil_lt_add_one r
    have h2 : (w : ℝ) ≤ (⌈r⌉ : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    by_contra hlt
    push Not at hlt
    have h1 : ⌈r⌉ ≤ w - 1 := by omega
    have h2 : r ≤ ((w - 1 : ℤ) : ℝ) := Int.ceil_le.mp h1
    push_cast at h2
    linarith

private lemma farkas_det_bound_scaled {Δ G a₁ c₁ a₂ c₂ a c : ℤ}
    (_hG : 1 ≤ G)
    (ha₁_lo : 1 ≤ a₁) (ha₁_hi : G * a₁ ≤ Δ)
    (hc₁_lo : 0 ≤ c₁)
    (ha₂_lo : 0 ≤ a₂)
    (hc₂_lo : 1 ≤ c₂) (hc₂_hi : G * c₂ ≤ Δ)
    (ha_hi : a ≤ Δ) (hc_hi : c ≤ Δ)
    (hD_lo : 1 ≤ a₁ * c₂ - c₁ * a₂) (hD_hi : G * (a₁ * c₂ - c₁ * a₂) ≤ Δ)
    (hD1_lo : 0 ≤ a * c₂ - c * a₂) (hD1_hi : a * c₂ - c * a₂ ≤ Δ)
    (hD2_lo : 0 ≤ a₁ * c - c₁ * a) (hD2_hi : a₁ * c - c₁ * a ≤ Δ) :
    (a₁ - 1) * (a * c₂ - c * a₂) + (c₂ - 1) * (a₁ * c - c₁ * a) ≤
      (Δ - G) * (a₁ * c₂ - c₁ * a₂) := by
  set D := a₁ * c₂ - c₁ * a₂
  set D₁ := a * c₂ - c * a₂
  set D₂ := a₁ * c - c₁ * a
  have hrow1 : a₁ * D₁ + a₂ * D₂ = a * D := by dsimp [D, D₁, D₂]; ring
  have hrow2 : c₁ * D₁ + c₂ * D₂ = c * D := by dsimp [D, D₁, D₂]; ring
  have hrow1_le : a₁ * D₁ + a₂ * D₂ ≤ Δ * D := by
    rw [hrow1]; exact mul_le_mul_of_nonneg_right ha_hi (by omega)
  have hrow2_le : c₁ * D₁ + c₂ * D₂ ≤ Δ * D := by
    rw [hrow2]; exact mul_le_mul_of_nonneg_right hc_hi (by omega)
  have hΔ_nn : 0 ≤ Δ := by nlinarith
  by_cases ha1_eq : a₁ = 1
  · have hmul : c₂ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ c₂ * ((Δ - G) * D) := by
      have h1 : c₂ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) = (c₂ - 1) * (c₂ * D₂) := by
        rw [ha1_eq]; ring
      have h2 : c₂ * D₂ ≤ Δ * D := by nlinarith
      have h3 : (c₂ - 1) * (c₂ * D₂) ≤ (c₂ - 1) * (Δ * D) :=
        mul_le_mul_of_nonneg_left h2 (by omega)
      nlinarith
    exact le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < c₂)
  by_cases hc2_eq : c₂ = 1
  · have hmul : a₁ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ a₁ * ((Δ - G) * D) := by
      have h1 : a₁ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) = (a₁ - 1) * (a₁ * D₁) := by
        rw [hc2_eq]; ring
      have h2 : a₁ * D₁ ≤ Δ * D := by nlinarith
      have h3 : (a₁ - 1) * (a₁ * D₁) ≤ (a₁ - 1) * (Δ * D) :=
        mul_le_mul_of_nonneg_left h2 (by omega)
      nlinarith
    exact le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < a₁)
  by_cases hsum : a₁ + c₂ - 2 ≤ D - 1
  · nlinarith
  · set Dw₁ := (a₁ - 1) * c₂ - c₁ * (c₂ - 1)
    set Dw₂ := a₁ * (c₂ - 1) - (a₁ - 1) * a₂
    by_cases h1 : Dw₁ < 0
    · have hmul : c₂ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ c₂ * ((Δ - G) * D) := by
        have hstep1 : c₂ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤
            (c₂ - 1) * (c₁ * D₁ + c₂ * D₂) := by
          have : (a₁ - 1) * c₂ ≤ c₁ * (c₂ - 1) := by dsimp [Dw₁] at h1; omega
          nlinarith
        have hstep2 : (c₂ - 1) * (c₁ * D₁ + c₂ * D₂) ≤ (c₂ - 1) * (Δ * D) :=
          mul_le_mul_of_nonneg_left hrow2_le (by omega)
        nlinarith
      exact le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < c₂)
    by_cases h2 : Dw₂ < 0
    · have hmul : a₁ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ a₁ * ((Δ - G) * D) := by
        have hstep1 : a₁ * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤
            (a₁ - 1) * (a₁ * D₁ + a₂ * D₂) := by
          have : a₁ * (c₂ - 1) ≤ (a₁ - 1) * a₂ := by dsimp [Dw₂] at h2; omega
          nlinarith
        have hstep2 : (a₁ - 1) * (a₁ * D₁ + a₂ * D₂) ≤ (a₁ - 1) * (Δ * D) :=
          mul_le_mul_of_nonneg_left hrow1_le (by omega)
        nlinarith
      exact le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < a₁)
    push Not at h1 h2
    have hid : D * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) =
        Dw₁ * (a₁ * D₁ + a₂ * D₂) + Dw₂ * (c₁ * D₁ + c₂ * D₂) := by
      dsimp [D, Dw₁, Dw₂]; ring
    have hmul : D * ((a₁ - 1) * D₁ + (c₂ - 1) * D₂) ≤ D * ((Dw₁ + Dw₂) * Δ) := by
      rw [hid]
      have h1' := mul_le_mul_of_nonneg_left hrow1_le h1
      have h2' := mul_le_mul_of_nonneg_left hrow2_le h2
      linarith
    have hle1 : (a₁ - 1) * D₁ + (c₂ - 1) * D₂ ≤ (Dw₁ + Dw₂) * Δ :=
      le_of_mul_le_mul_left hmul (by omega : (0 : ℤ) < D)
    have hprod_nonneg : 0 ≤ (c₁ - (a₁ - 1)) * ((c₂ - 1) - a₂) := by
      by_cases hc : c₁ ≤ a₁ - 1
      · by_cases ha : a₂ ≤ c₂ - 1
        · exfalso
          have hmul_ca : c₁ * a₂ ≤ (a₁ - 1) * (c₂ - 1) :=
            mul_le_mul hc ha ha₂_lo (by omega)
          have hD_ge : a₁ + c₂ - 1 ≤ D := by dsimp [D]; linarith
          omega
        · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · by_cases ha : a₂ ≤ c₂ - 1
        · exact mul_nonneg (by omega) (by omega)
        · exfalso
          have hmul_ca : a₁ * c₂ ≤ c₁ * a₂ :=
            mul_le_mul (by omega) (by omega) (by omega) (by omega)
          have hD_le : D ≤ 0 := by dsimp [D]; linarith
          omega
    have hDw_le : Dw₁ + Dw₂ ≤ D - 1 := by
      have hfac : D - (Dw₁ + Dw₂) = 1 + (c₁ - (a₁ - 1)) * ((c₂ - 1) - a₂) := by
        dsimp [D, Dw₁, Dw₂]; ring
      linarith
    have hstep : (Dw₁ + Dw₂) * Δ ≤ (D - 1) * Δ :=
      mul_le_mul_of_nonneg_right hDw_le hΔ_nn
    have hstep2 : (D - 1) * Δ ≤ (Δ - G) * D := by nlinarith only [hD_lo, hD_hi]
    linarith

private lemma two_point_cover_scaled {Δ G : ℕ} {a₁ c₁ a₂ c₂ a c : ℤ} {α β : ℝ}
    (hG : 1 ≤ G) (hGΔ : G ≤ Δ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (ha₁_lo : 1 ≤ a₁) (ha₁_hi : (G : ℤ) * a₁ ≤ Δ) (hc₁_lo : 0 ≤ c₁)
    (ha₂_lo : 0 ≤ a₂) (hc₂_lo : 1 ≤ c₂) (hc₂_hi : (G : ℤ) * c₂ ≤ Δ)
    (ha_hi : a ≤ Δ) (hc_hi : c ≤ Δ)
    (hdet12 : (G : ℤ) * |a₁ * c₂ - c₁ * a₂| ≤ Δ)
    (hdet1 : |a * c₁ - c * a₁| ≤ Δ)
    (hdet2 : |a * c₂ - c * a₂| ≤ Δ)
    (hb1 : (a₁ : ℝ) * α + (c₁ : ℝ) * β ≤ (a₁ : ℝ) - 1)
    (hb2 : (a₂ : ℝ) * α + (c₂ : ℝ) * β ≤ (c₂ : ℝ) - 1) :
    (a : ℝ) * α + (c : ℝ) * β ≤ (Δ : ℝ) - (G : ℝ) := by
  have ha₁_pos : (0 : ℝ) < a₁ := by exact_mod_cast (by omega : (0 : ℤ) < a₁)
  have hc₂_pos : (0 : ℝ) < c₂ := by exact_mod_cast (by omega : (0 : ℤ) < c₂)
  have hGΔ_r : (G : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hGΔ
  by_cases ha_le0 : a ≤ 0
  · by_cases hc_le0 : c ≤ 0
    · have ha_r : (a : ℝ) ≤ 0 := by exact_mod_cast ha_le0
      have hc_r : (c : ℝ) ≤ 0 := by exact_mod_cast hc_le0
      have h1 : (a : ℝ) * α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_r hα
      have h2 : (c : ℝ) * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_r hβ
      linarith
    · push Not at hc_le0
      have ha_r : (a : ℝ) ≤ 0 := by exact_mod_cast ha_le0
      have hc_r : (0 : ℝ) ≤ c := by exact_mod_cast hc_le0.le
      have hc_le : (c : ℝ) ≤ Δ := by exact_mod_cast hc_hi
      have hc₂_le : (G : ℝ) * (c₂ : ℝ) ≤ Δ := by exact_mod_cast hc₂_hi
      have hc₂_ge : (1 : ℝ) ≤ c₂ := by exact_mod_cast hc₂_lo
      have ha₂_r : (0 : ℝ) ≤ a₂ := by exact_mod_cast ha₂_lo
      have hmul : (c₂ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤ (c₂ : ℝ) * ((Δ : ℝ) - (G : ℝ)) := by
        have h1 : (a : ℝ) * α ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha_r hα
        have h2 : (c₂ : ℝ) * β ≤ (c₂ : ℝ) - 1 := by nlinarith only [hb2, ha₂_r, hα]
        have h3 : (c₂ : ℝ) * ((c : ℝ) * β) = (c : ℝ) * ((c₂ : ℝ) * β) := by ring
        have h4 : (c : ℝ) * ((c₂ : ℝ) * β) ≤ (c : ℝ) * ((c₂ : ℝ) - 1) :=
          mul_le_mul_of_nonneg_left h2 hc_r
        nlinarith only [h1, h3, h4, hc_le, hc₂_le, hc₂_ge, hc₂_pos]
      exact le_of_mul_le_mul_left hmul hc₂_pos
  push Not at ha_le0
  by_cases hc_le0 : c ≤ 0
  · have hc_r : (c : ℝ) ≤ 0 := by exact_mod_cast hc_le0
    have ha_r : (0 : ℝ) ≤ a := by exact_mod_cast ha_le0.le
    have ha_le : (a : ℝ) ≤ Δ := by exact_mod_cast ha_hi
    have ha₁_le : (G : ℝ) * (a₁ : ℝ) ≤ Δ := by exact_mod_cast ha₁_hi
    have ha₁_ge : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁_lo
    have hc₁_r : (0 : ℝ) ≤ c₁ := by exact_mod_cast hc₁_lo
    have hmul : (a₁ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤ (a₁ : ℝ) * ((Δ : ℝ) - (G : ℝ)) := by
      have h1 : (c : ℝ) * β ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc_r hβ
      have h2 : (a₁ : ℝ) * α ≤ (a₁ : ℝ) - 1 := by nlinarith only [hb1, hc₁_r, hβ]
      have h3 : (a₁ : ℝ) * ((a : ℝ) * α) = (a : ℝ) * ((a₁ : ℝ) * α) := by ring
      have h4 : (a : ℝ) * ((a₁ : ℝ) * α) ≤ (a : ℝ) * ((a₁ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left h2 ha_r
      nlinarith only [h1, h3, h4, ha_le, ha₁_le, ha₁_ge, ha₁_pos]
    exact le_of_mul_le_mul_left hmul ha₁_pos
  push Not at hc_le0
  by_cases hcase1 : a₁ * c - c₁ * a ≤ 0
  · have hmul : (a₁ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤ (a₁ : ℝ) * ((Δ : ℝ) - (G : ℝ)) := by
      have h1 : (a₁ : ℝ) * c ≤ (c₁ : ℝ) * a := by exact_mod_cast (by omega : a₁ * c ≤ c₁ * a)
      have ha_r : (0 : ℝ) ≤ a := by exact_mod_cast ha_le0.le
      have ha_le : (a : ℝ) ≤ Δ := by exact_mod_cast ha_hi
      have ha₁_le : (G : ℝ) * (a₁ : ℝ) ≤ Δ := by exact_mod_cast ha₁_hi
      have ha₁_ge : (1 : ℝ) ≤ a₁ := by exact_mod_cast ha₁_lo
      have h2 : (a₁ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤
          (a : ℝ) * ((a₁ : ℝ) * α + (c₁ : ℝ) * β) := by nlinarith only [h1, hβ]
      have h3 : (a : ℝ) * ((a₁ : ℝ) * α + (c₁ : ℝ) * β) ≤ (a : ℝ) * ((a₁ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hb1 ha_r
      nlinarith only [h2, h3, ha_le, ha₁_le, ha₁_ge]
    exact le_of_mul_le_mul_left hmul ha₁_pos
  by_cases hcase2 : a * c₂ - c * a₂ ≤ 0
  · have hmul : (c₂ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤ (c₂ : ℝ) * ((Δ : ℝ) - (G : ℝ)) := by
      have h1 : (a : ℝ) * c₂ ≤ (c : ℝ) * a₂ := by exact_mod_cast (by omega : a * c₂ ≤ c * a₂)
      have hc_r : (0 : ℝ) ≤ c := by exact_mod_cast hc_le0.le
      have hc_le : (c : ℝ) ≤ Δ := by exact_mod_cast hc_hi
      have hc₂_le : (G : ℝ) * (c₂ : ℝ) ≤ Δ := by exact_mod_cast hc₂_hi
      have hc₂_ge : (1 : ℝ) ≤ c₂ := by exact_mod_cast hc₂_lo
      have h2 : (c₂ : ℝ) * ((a : ℝ) * α + (c : ℝ) * β) ≤
          (c : ℝ) * ((a₂ : ℝ) * α + (c₂ : ℝ) * β) := by nlinarith only [h1, hα]
      have h3 : (c : ℝ) * ((a₂ : ℝ) * α + (c₂ : ℝ) * β) ≤ (c : ℝ) * ((c₂ : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hb2 hc_r
      nlinarith only [h2, h3, hc_le, hc₂_le, hc₂_ge]
    exact le_of_mul_le_mul_left hmul hc₂_pos
  push Not at hcase1 hcase2
  have hD_pos : 0 < a₁ * c₂ - c₁ * a₂ := by
    have hmul : a * (c₁ * a₂) < a * (a₁ * c₂) := by nlinarith
    nlinarith
  have hD_hi : (G : ℤ) * (a₁ * c₂ - c₁ * a₂) ≤ Δ := by
    have : a₁ * c₂ - c₁ * a₂ = |a₁ * c₂ - c₁ * a₂| := (abs_of_pos hD_pos).symm
    rw [this]; exact hdet12
  have hD1_hi : a * c₂ - c * a₂ ≤ Δ := (le_abs_self _).trans hdet2
  have hD2_hi : a₁ * c - c₁ * a ≤ Δ := by
    have : a₁ * c - c₁ * a = -(a * c₁ - c * a₁) := by ring
    linarith [neg_le_abs (a * c₁ - c * a₁)]
  have hint := farkas_det_bound_scaled (Δ := (Δ : ℤ)) (G := (G : ℤ)) (by exact_mod_cast hG)
    ha₁_lo ha₁_hi hc₁_lo ha₂_lo hc₂_lo hc₂_hi
    ha_hi hc_hi (by omega) hD_hi (by omega) hD1_hi (by omega) hD2_hi
  have hint_r : ((a₁ : ℝ) - 1) * ((a : ℝ) * c₂ - (c : ℝ) * a₂) +
      ((c₂ : ℝ) - 1) * ((a₁ : ℝ) * c - (c₁ : ℝ) * a) ≤
      ((Δ : ℝ) - (G : ℝ)) * ((a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂) := by
    exact_mod_cast hint
  have hD_r_pos : (0 : ℝ) < (a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂ := by exact_mod_cast hD_pos
  have hD1_r_nn : (0 : ℝ) ≤ (a : ℝ) * c₂ - (c : ℝ) * a₂ := by exact_mod_cast hcase2.le
  have hD2_r_nn : (0 : ℝ) ≤ (a₁ : ℝ) * c - (c₁ : ℝ) * a := by exact_mod_cast hcase1.le
  have hid : ((a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂) * ((a : ℝ) * α + (c : ℝ) * β) =
      ((a : ℝ) * c₂ - (c : ℝ) * a₂) * ((a₁ : ℝ) * α + (c₁ : ℝ) * β) +
      ((a₁ : ℝ) * c - (c₁ : ℝ) * a) * ((a₂ : ℝ) * α + (c₂ : ℝ) * β) := by ring
  have hmul : ((a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂) * ((a : ℝ) * α + (c : ℝ) * β) ≤
      ((a₁ : ℝ) * c₂ - (c₁ : ℝ) * a₂) * ((Δ : ℝ) - (G : ℝ)) := by
    rw [hid]
    nlinarith
  exact le_of_mul_le_mul_left hmul hD_r_pos

/-! ### Part 2: 2D Unimodular Cone Descent & Scaled 2D Objective Proximity -/

private def idot (u v : ℤ × ℤ) : ℤ := u.1 * v.1 + u.2 * v.2
private def det2 (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1
private def rdot (u : ℤ × ℤ) (p : ℝ × ℝ) : ℝ := (u.1 : ℝ) * p.1 + (u.2 : ℝ) * p.2

private lemma proximity_1d_obj {n D g t₀ : ℕ} (hg : 1 ≤ g) (ht₀ : 1 ≤ t₀) (hGtD : g * t₀ ≤ D)
    (b : Fin n → ℤ × ℤ) (bc : ℤ × ℤ) (p : ℝ × ℝ)
    (hiso : ∀ w : ℤ × ℤ, (∀ j, 0 ≤ idot (b j) w ∧ (idot (b j) w : ℝ) < rdot (b j) p + 1) →
      w = (0, 0))
    (r : ℤ × ℤ) (hr_ne : r ≠ (0, 0))
    (hr_bd : ∀ j, 0 ≤ idot (b j) r ∧ ((g * t₀ : ℕ) : ℤ) * idot (b j) r ≤ D)
    (hrc_bd : (t₀ : ℤ) * |idot bc r| ≤ D)
    (t : ℝ) (ht : 0 ≤ t) (hp : p.1 = t * (r.1 : ℝ) ∧ p.2 = t * (r.2 : ℝ)) :
    rdot bc p ≤ (D : ℝ) - (g : ℝ) := by
  have hdot : ∀ j, rdot (b j) p = t * (idot (b j) r : ℝ) := by
    intro j; dsimp [rdot, idot]; rw [hp.1, hp.2]; push_cast; ring
  have hdotc : rdot bc p = t * (idot bc r : ℝ) := by
    dsimp [rdot, idot]; rw [hp.1, hp.2]; push_cast; ring
  have hnot : ¬ (∀ j, 0 ≤ idot (b j) r ∧ (idot (b j) r : ℝ) < rdot (b j) p + 1) :=
    fun h => hr_ne (hiso r h)
  push Not at hnot
  obtain ⟨j₁, hj₁⟩ := hnot
  have hj₁_le : rdot (b j₁) p + 1 ≤ (idot (b j₁) r : ℝ) := hj₁ (hr_bd j₁).1
  rw [hdot j₁] at hj₁_le
  have hr1_hi : ((g * t₀ : ℕ) : ℤ) * idot (b j₁) r ≤ D := (hr_bd j₁).2
  have hr1_lo : 1 ≤ idot (b j₁) r := by
    have : (0 : ℝ) ≤ t * (idot (b j₁) r : ℝ) :=
      mul_nonneg ht (by exact_mod_cast (hr_bd j₁).1)
    have : (1 : ℝ) ≤ (idot (b j₁) r : ℝ) := by linarith
    exact_mod_cast this
  have hGt_pos : 1 ≤ g * t₀ := Nat.mul_pos hg ht₀
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < g * t₀) hGtD)
  have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast (by omega : 0 < t₀)
  have ht₀_ge1 : (1 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
  have hGt_r : ((g * t₀ : ℕ) : ℝ) ≤ D := by exact_mod_cast hGtD
  have ht_le : t ≤ ((D : ℝ) - ((g * t₀ : ℕ) : ℝ)) / (D : ℝ) := by
    have hr1_pos : (0 : ℝ) < (idot (b j₁) r : ℝ) := by exact_mod_cast (by omega : 0 < idot (b j₁) r)
    have hr1_r : ((g * t₀ : ℕ) : ℝ) * (idot (b j₁) r : ℝ) ≤ D := by exact_mod_cast hr1_hi
    rw [le_div_iff₀ hD_pos]
    nlinarith only [hj₁_le, hr1_r, hr1_pos, hD_pos]
  rw [hdotc]
  by_cases hcr : idot bc r ≤ 0
  · have hcr_r : (idot bc r : ℝ) ≤ 0 := by exact_mod_cast hcr
    have h1 : t * (idot bc r : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht hcr_r
    have hgd : (g : ℝ) ≤ D := by
      have : g ≤ D := le_trans (Nat.le_mul_of_pos_right g (by omega : 0 < t₀)) hGtD
      exact_mod_cast this
    linarith
  · push Not at hcr
    have hcr_nn : (0 : ℝ) ≤ (t₀ : ℝ) * (idot bc r : ℝ) := by
      exact_mod_cast (mul_nonneg (by omega : (0 : ℤ) ≤ t₀) hcr.le)
    have hcr_le : (t₀ : ℝ) * (idot bc r : ℝ) ≤ (D : ℝ) := by
      have : (t₀ : ℤ) * idot bc r ≤ D := by
        calc (t₀ : ℤ) * idot bc r ≤ (t₀ : ℤ) * |idot bc r| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (by omega)
          _ ≤ D := hrc_bd
      exact_mod_cast this
    have hmul : (t₀ : ℝ) * (t * (idot bc r : ℝ)) ≤ (D : ℝ) - ((g * t₀ : ℕ) : ℝ) := by
      have h1 : t * ((t₀ : ℝ) * (idot bc r : ℝ)) ≤
          (((D : ℝ) - ((g * t₀ : ℕ) : ℝ)) / (D : ℝ)) * (D : ℝ) := by
        apply mul_le_mul ht_le hcr_le hcr_nn
        exact div_nonneg (by linarith) hD_pos.le
      rw [div_mul_cancel₀ _ hD_pos.ne'] at h1
      linarith
    have hfinal : (t₀ : ℝ) * (t * (idot bc r : ℝ)) ≤ (t₀ : ℝ) * ((D : ℝ) - (g : ℝ)) := by
      have hcast : ((g * t₀ : ℕ) : ℝ) = (g : ℝ) * (t₀ : ℝ) := by push_cast; ring
      rw [hcast] at hmul
      nlinarith only [hmul, ht₀_ge1, hD_pos]
    exact le_of_mul_le_mul_left hfinal ht₀_pos

private lemma unimodular_cone_descent_obj {n D G t₀ : ℕ} (hG : 1 ≤ G) (ht₀ : 1 ≤ t₀)
    (b : Fin n → ℤ × ℤ) (bc : ℤ × ℤ) (p : ℝ × ℝ) :
    ∀ d : ℕ, 1 ≤ d →
    ∀ u v : ℤ × ℤ,
      det2 u v = (d : ℤ) →
      (∀ j, 0 ≤ idot (b j) u ∧ (G : ℤ) * idot (b j) u ≤ D) →
      (∀ j, 0 ≤ idot (b j) v ∧ (G : ℤ) * idot (b j) v ≤ D) →
      (t₀ : ℤ) * |idot bc u| ≤ D →
      (t₀ : ℤ) * |idot bc v| ≤ D →
      (∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        p.1 = s * (u.1 : ℝ) + t * (v.1 : ℝ) ∧ p.2 = s * (u.2 : ℝ) + t * (v.2 : ℝ)) →
      (∃ w : ℤ × ℤ, w ≠ (0, 0) ∧
        (∀ j, 0 ≤ idot (b j) w ∧ (G : ℤ) * idot (b j) w ≤ D) ∧
        (t₀ : ℤ) * |idot bc w| ≤ D ∧
        ∃ t : ℝ, 0 ≤ t ∧ p.1 = t * (w.1 : ℝ) ∧ p.2 = t * (w.2 : ℝ)) ∨
      (∃ e₁ e₂ : ℤ × ℤ, det2 e₁ e₂ = 1 ∧
        (∀ j, 0 ≤ idot (b j) e₁ ∧ (G : ℤ) * idot (b j) e₁ ≤ D) ∧
        (∀ j, 0 ≤ idot (b j) e₂ ∧ (G : ℤ) * idot (b j) e₂ ≤ D) ∧
        (t₀ : ℤ) * |idot bc e₁| ≤ D ∧
        (t₀ : ℤ) * |idot bc e₂| ≤ D ∧
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
          p.1 = α * (e₁.1 : ℝ) + β * (e₂.1 : ℝ) ∧ p.2 = α * (e₁.2 : ℝ) + β * (e₂.2 : ℝ)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd u v hdet hu hv hcu hcv ⟨s, t, hs, ht, hp1, hp2⟩
    by_cases hd1 : d = 1
    · right
      refine ⟨u, v, ?_, hu, hv, hcu, hcv, s, t, hs, ht, hp1, hp2⟩
      rw [hdet, hd1]; rfl
    · have hD_ge2 : (2 : ℤ) ≤ (d : ℤ) := by omega
      set dd : ℤ := (d : ℤ)
      have hD_pos : (0 : ℤ) < dd := by omega
      have hex_z : ∃ z : ℤ × ℤ, ¬ (dd ∣ det2 z v ∧ dd ∣ det2 u z) := by
        by_contra hall
        push Not at hall
        have h1 := hall (1, 0)
        have h2 := hall (0, 1)
        have hv2 : dd ∣ v.2 := by simpa [det2] using h1.1
        have hu2 : dd ∣ u.2 := by
          have : dd ∣ -u.2 := by simpa [det2] using h1.2
          exact dvd_neg.mp this
        have hv1 : dd ∣ v.1 := by
          have : dd ∣ -v.1 := by simpa [det2] using h2.1
          exact dvd_neg.mp this
        have hu1 : dd ∣ u.1 := by simpa [det2] using h2.2
        obtain ⟨a, ha⟩ := hu1
        obtain ⟨c, hc⟩ := hv2
        obtain ⟨e, he⟩ := hu2
        obtain ⟨f, hf⟩ := hv1
        have hDsq : dd * dd ∣ dd := by
          refine ⟨a * c - e * f, ?_⟩
          have : u.1 * v.2 - u.2 * v.1 = dd := hdet
          rw [ha, hc, he, hf] at this
          linarith
        obtain ⟨k, hk⟩ := hDsq
        have hDk : dd * k = 1 := by nlinarith
        have : dd ≤ 1 := by
          have hk_pos : 1 ≤ k := by nlinarith
          nlinarith
        omega
      obtain ⟨z, hz⟩ := hex_z
      let q₁ := det2 z v / dd
      let q₂ := det2 u z / dd
      let A₀ := det2 z v % dd
      let B₀ := det2 u z % dd
      let w' : ℤ × ℤ := (z.1 - q₁ * u.1 - q₂ * v.1, z.2 - q₁ * u.2 - q₂ * v.2)
      have hA₀_lo : 0 ≤ A₀ := Int.emod_nonneg _ hD_pos.ne'
      have hA₀_hi : A₀ < dd := Int.emod_lt_of_pos _ hD_pos
      have hB₀_lo : 0 ≤ B₀ := Int.emod_nonneg _ hD_pos.ne'
      have hB₀_hi : B₀ < dd := Int.emod_lt_of_pos _ hD_pos
      have hAB_ne : A₀ ≠ 0 ∨ B₀ ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hz ⟨Int.dvd_of_emod_eq_zero hboth.1, Int.dvd_of_emod_eq_zero hboth.2⟩
      have hw'_comb : dd * w'.1 = A₀ * u.1 + B₀ * v.1 ∧ dd * w'.2 = A₀ * u.2 + B₀ * v.2 := by
        have hdiv1 : dd * q₁ + A₀ = det2 z v := Int.mul_ediv_add_emod (det2 z v) dd
        have hdiv2 : dd * q₂ + B₀ = det2 u z := Int.mul_ediv_add_emod (det2 u z) dd
        have hcr1 : dd * z.1 = det2 z v * u.1 + det2 u z * v.1 := by
          rw [← hdet]; dsimp [det2]; ring
        have hcr2 : dd * z.2 = det2 z v * u.2 + det2 u z * v.2 := by
          rw [← hdet]; dsimp [det2]; ring
        constructor
        · dsimp [w']
          calc dd * (z.1 - q₁ * u.1 - q₂ * v.1)
              = dd * z.1 - (dd * q₁) * u.1 - (dd * q₂) * v.1 := by ring
            _ = (det2 z v - dd * q₁) * u.1 + (det2 u z - dd * q₂) * v.1 := by rw [hcr1]; ring
            _ = A₀ * u.1 + B₀ * v.1 := by rw [← hdiv1, ← hdiv2]; ring
        · dsimp [w']
          calc dd * (z.2 - q₁ * u.2 - q₂ * v.2)
              = dd * z.2 - (dd * q₁) * u.2 - (dd * q₂) * v.2 := by ring
            _ = (det2 z v - dd * q₁) * u.2 + (det2 u z - dd * q₂) * v.2 := by rw [hcr2]; ring
            _ = A₀ * u.2 + B₀ * v.2 := by rw [← hdiv1, ← hdiv2]; ring
      have hex_w : ∃ (w : ℤ × ℤ) (A B : ℤ),
          0 ≤ A ∧ A < dd ∧ 0 ≤ B ∧ B < dd ∧ 0 < A + B ∧ A + B ≤ dd ∧
          dd * w.1 = A * u.1 + B * v.1 ∧ dd * w.2 = A * u.2 + B * v.2 := by
        by_cases hle : A₀ + B₀ ≤ dd
        · exact ⟨w', A₀, B₀, hA₀_lo, hA₀_hi, hB₀_lo, hB₀_hi, by omega, hle, hw'_comb.1, hw'_comb.2⟩
        · refine ⟨(u.1 + v.1 - w'.1, u.2 + v.2 - w'.2), dd - A₀, dd - B₀,
            by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩
          · dsimp; linarith [hw'_comb.1]
          · dsimp; linarith [hw'_comb.2]
      obtain ⟨w, A, B, hA_lo, hA_hi, hB_lo, hB_hi, hAB_pos, hAB_le, hw1, hw2⟩ := hex_w
      have hw_bd : ∀ j, 0 ≤ idot (b j) w ∧ (G : ℤ) * idot (b j) w ≤ D := by
        intro j
        have hlin : dd * idot (b j) w = A * idot (b j) u + B * idot (b j) v := by
          dsimp [idot]
          calc dd * ((b j).1 * w.1 + (b j).2 * w.2)
              = (b j).1 * (dd * w.1) + (b j).2 * (dd * w.2) := by ring
            _ = (b j).1 * (A * u.1 + B * v.1) + (b j).2 * (A * u.2 + B * v.2) := by rw [hw1, hw2]
            _ = A * ((b j).1 * u.1 + (b j).2 * u.2) + B * ((b j).1 * v.1 + (b j).2 * v.2) := by ring
        constructor
        · have : 0 ≤ dd * idot (b j) w := by
            rw [hlin]
            exact add_nonneg (mul_nonneg hA_lo (hu j).1) (mul_nonneg hB_lo (hv j).1)
          nlinarith
        · have : dd * ((G : ℤ) * idot (b j) w) ≤ dd * (D : ℤ) := by
            have hlinG : dd * ((G : ℤ) * idot (b j) w) =
                A * ((G : ℤ) * idot (b j) u) + B * ((G : ℤ) * idot (b j) v) := by
              calc dd * ((G : ℤ) * idot (b j) w) = (G : ℤ) * (dd * idot (b j) w) := by ring
                _ = (G : ℤ) * (A * idot (b j) u + B * idot (b j) v) := by rw [hlin]
                _ = A * ((G : ℤ) * idot (b j) u) + B * ((G : ℤ) * idot (b j) v) := by ring
            rw [hlinG]
            have h1 := mul_le_mul_of_nonneg_left (hu j).2 hA_lo
            have h2 := mul_le_mul_of_nonneg_left (hv j).2 hB_lo
            nlinarith
          exact le_of_mul_le_mul_left this hD_pos
      have hcw_bd : (t₀ : ℤ) * |idot bc w| ≤ D := by
        have hlin : dd * idot bc w = A * idot bc u + B * idot bc v := by
          dsimp [idot]
          calc dd * (bc.1 * w.1 + bc.2 * w.2)
              = bc.1 * (dd * w.1) + bc.2 * (dd * w.2) := by ring
            _ = bc.1 * (A * u.1 + B * v.1) + bc.2 * (A * u.2 + B * v.2) := by rw [hw1, hw2]
            _ = A * (bc.1 * u.1 + bc.2 * u.2) + B * (bc.1 * v.1 + bc.2 * v.2) := by ring
        have habs : dd * ((t₀ : ℤ) * |idot bc w|) ≤ dd * (D : ℤ) := by
          have ht₀_nn : (0 : ℤ) ≤ t₀ := by omega
          have h1 : dd * ((t₀ : ℤ) * |idot bc w|) = (t₀ : ℤ) * |dd * idot bc w| := by
            rw [abs_mul, abs_of_pos hD_pos]; ring
          rw [h1, hlin]
          have htri : |A * idot bc u + B * idot bc v| ≤ |A * idot bc u| + |B * idot bc v| :=
            abs_add_le _ _
          rw [abs_mul, abs_mul, abs_of_nonneg hA_lo, abs_of_nonneg hB_lo] at htri
          have h2 : (t₀ : ℤ) * |A * idot bc u + B * idot bc v| ≤
              A * ((t₀ : ℤ) * |idot bc u|) + B * ((t₀ : ℤ) * |idot bc v|) := by
            have := mul_le_mul_of_nonneg_left htri ht₀_nn
            linarith
          have h3 := mul_le_mul_of_nonneg_left hcu hA_lo
          have h4 := mul_le_mul_of_nonneg_left hcv hB_lo
          nlinarith
        exact le_of_mul_le_mul_left habs hD_pos
      have hdet_uw : det2 u w = B := by
        have : dd * det2 u w = dd * B := by
          calc dd * det2 u w = u.1 * (dd * w.2) - u.2 * (dd * w.1) := by dsimp [det2]; ring
            _ = u.1 * (A * u.2 + B * v.2) - u.2 * (A * u.1 + B * v.1) := by rw [hw1, hw2]
            _ = B * (u.1 * v.2 - u.2 * v.1) := by ring
            _ = dd * B := by rw [show u.1 * v.2 - u.2 * v.1 = dd from hdet]; ring
        exact mul_left_cancel₀ hD_pos.ne' this
      have hdet_wv : det2 w v = A := by
        have : dd * det2 w v = dd * A := by
          calc dd * det2 w v = (dd * w.1) * v.2 - (dd * w.2) * v.1 := by dsimp [det2]; ring
            _ = (A * u.1 + B * v.1) * v.2 - (A * u.2 + B * v.2) * v.1 := by rw [hw1, hw2]
            _ = A * (u.1 * v.2 - u.2 * v.1) := by ring
            _ = dd * A := by rw [show u.1 * v.2 - u.2 * v.1 = dd from hdet]; ring
        exact mul_left_cancel₀ hD_pos.ne' this
      have hw1_r : (dd : ℝ) * (w.1 : ℝ) = (A : ℝ) * (u.1 : ℝ) + (B : ℝ) * (v.1 : ℝ) := by
        exact_mod_cast hw1
      have hw2_r : (dd : ℝ) * (w.2 : ℝ) = (A : ℝ) * (u.2 : ℝ) + (B : ℝ) * (v.2 : ℝ) := by
        exact_mod_cast hw2
      have hD_r_pos : (0 : ℝ) < (dd : ℝ) := by exact_mod_cast hD_pos
      by_cases hA0 : A = 0
      · have hB_pos : 0 < B := by omega
        have hB_r_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
        have hv1 : (v.1 : ℝ) = ((dd : ℝ) / (B : ℝ)) * (w.1 : ℝ) := by
          rw [hA0, Int.cast_zero, zero_mul, zero_add] at hw1_r
          field_simp [hB_r_pos.ne']; linarith
        have hv2 : (v.2 : ℝ) = ((dd : ℝ) / (B : ℝ)) * (w.2 : ℝ) := by
          rw [hA0, Int.cast_zero, zero_mul, zero_add] at hw2_r
          field_simp [hB_r_pos.ne']; linarith
        apply ih B.toNat (by omega) (by omega) u w (by rw [hdet_uw]; omega) hu hw_bd hcu hcw_bd
        refine ⟨s, t * ((dd : ℝ) / (B : ℝ)), hs, mul_nonneg ht (div_nonneg hD_r_pos.le hB_r_pos.le), ?_, ?_⟩
        · rw [hp1, hv1]; ring
        · rw [hp2, hv2]; ring
      by_cases hB0 : B = 0
      · have hA_pos : 0 < A := by omega
        have hA_r_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
        have hu1 : (u.1 : ℝ) = ((dd : ℝ) / (A : ℝ)) * (w.1 : ℝ) := by
          rw [hB0, Int.cast_zero, zero_mul, add_zero] at hw1_r
          field_simp [hA_r_pos.ne']; linarith
        have hu2 : (u.2 : ℝ) = ((dd : ℝ) / (A : ℝ)) * (w.2 : ℝ) := by
          rw [hB0, Int.cast_zero, zero_mul, add_zero] at hw2_r
          field_simp [hA_r_pos.ne']; linarith
        apply ih A.toNat (by omega) (by omega) w v (by rw [hdet_wv]; omega) hw_bd hv hcw_bd hcv
        refine ⟨s * ((dd : ℝ) / (A : ℝ)), t, mul_nonneg hs (div_nonneg hD_r_pos.le hA_r_pos.le), ht, ?_, ?_⟩
        · rw [hp1, hu1]; ring
        · rw [hp2, hu2]; ring
      · have hA_pos : 0 < A := by omega
        have hB_pos : 0 < B := by omega
        have hA_r_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA_pos
        have hB_r_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB_pos
        by_cases hcmp : t * (A : ℝ) ≤ s * (B : ℝ)
        · by_cases heq : t * (A : ℝ) = s * (B : ℝ)
          · left
            have hw_ne : w ≠ (0, 0) := by
              intro h0; have : det2 u w = 0 := by rw [h0]; simp [det2]
              omega
            refine ⟨w, hw_ne, hw_bd, hcw_bd, s * (dd : ℝ) / (A : ℝ),
              div_nonneg (mul_nonneg hs hD_r_pos.le) hA_r_pos.le, ?_, ?_⟩
            · have : (A : ℝ) * p.1 = s * ((dd : ℝ) * (w.1 : ℝ)) := by
                calc (A : ℝ) * p.1 = (A : ℝ) * (s * (u.1 : ℝ) + t * (v.1 : ℝ)) := by rw [hp1]
                  _ = s * ((A : ℝ) * (u.1 : ℝ)) + (t * (A : ℝ)) * (v.1 : ℝ) := by ring
                  _ = s * ((A : ℝ) * (u.1 : ℝ) + (B : ℝ) * (v.1 : ℝ)) := by rw [heq]; ring
                  _ = s * ((dd : ℝ) * (w.1 : ℝ)) := by rw [← hw1_r]
              field_simp [hA_r_pos.ne']; linarith
            · have : (A : ℝ) * p.2 = s * ((dd : ℝ) * (w.2 : ℝ)) := by
                calc (A : ℝ) * p.2 = (A : ℝ) * (s * (u.2 : ℝ) + t * (v.2 : ℝ)) := by rw [hp2]
                  _ = s * ((A : ℝ) * (u.2 : ℝ)) + (t * (A : ℝ)) * (v.2 : ℝ) := by ring
                  _ = s * ((A : ℝ) * (u.2 : ℝ) + (B : ℝ) * (v.2 : ℝ)) := by rw [heq]; ring
                  _ = s * ((dd : ℝ) * (w.2 : ℝ)) := by rw [← hw2_r]
              field_simp [hA_r_pos.ne']; linarith
          · apply ih B.toNat (by omega) (by omega) u w (by rw [hdet_uw]; omega) hu hw_bd hcu hcw_bd
            refine ⟨s - t * (A : ℝ) / (B : ℝ), t * (dd : ℝ) / (B : ℝ), ?_,
              div_nonneg (mul_nonneg ht hD_r_pos.le) hB_r_pos.le, ?_, ?_⟩
            · rw [sub_nonneg, div_le_iff₀ hB_r_pos]; exact hcmp
            · rw [hp1]
              have h1 : (B : ℝ) * ((s - t * (A : ℝ) / (B : ℝ)) * (u.1 : ℝ) +
                  t * (dd : ℝ) / (B : ℝ) * (w.1 : ℝ)) =
                  (B : ℝ) * (s * (u.1 : ℝ) + t * (v.1 : ℝ)) := by
                calc (B : ℝ) * ((s - t * (A : ℝ) / (B : ℝ)) * (u.1 : ℝ) +
                      t * (dd : ℝ) / (B : ℝ) * (w.1 : ℝ))
                    = (B : ℝ) * s * (u.1 : ℝ) - t * ((A : ℝ) * (u.1 : ℝ)) +
                        t * ((dd : ℝ) * (w.1 : ℝ)) := by field_simp [hB_r_pos.ne']
                  _ = (B : ℝ) * s * (u.1 : ℝ) - t * ((A : ℝ) * (u.1 : ℝ)) +
                        t * ((A : ℝ) * (u.1 : ℝ) + (B : ℝ) * (v.1 : ℝ)) := by rw [← hw1_r]
                  _ = (B : ℝ) * (s * (u.1 : ℝ) + t * (v.1 : ℝ)) := by ring
              exact mul_left_cancel₀ hB_r_pos.ne' h1.symm
            · rw [hp2]
              have h2 : (B : ℝ) * ((s - t * (A : ℝ) / (B : ℝ)) * (u.2 : ℝ) +
                  t * (dd : ℝ) / (B : ℝ) * (w.2 : ℝ)) =
                  (B : ℝ) * (s * (u.2 : ℝ) + t * (v.2 : ℝ)) := by
                calc (B : ℝ) * ((s - t * (A : ℝ) / (B : ℝ)) * (u.2 : ℝ) +
                      t * (dd : ℝ) / (B : ℝ) * (w.2 : ℝ))
                    = (B : ℝ) * s * (u.2 : ℝ) - t * ((A : ℝ) * (u.2 : ℝ)) +
                        t * ((dd : ℝ) * (w.2 : ℝ)) := by field_simp [hB_r_pos.ne']
                  _ = (B : ℝ) * s * (u.2 : ℝ) - t * ((A : ℝ) * (u.2 : ℝ)) +
                        t * ((A : ℝ) * (u.2 : ℝ) + (B : ℝ) * (v.2 : ℝ)) := by rw [← hw2_r]
                  _ = (B : ℝ) * (s * (u.2 : ℝ) + t * (v.2 : ℝ)) := by ring
              exact mul_left_cancel₀ hB_r_pos.ne' h2.symm
        · push Not at hcmp
          apply ih A.toNat (by omega) (by omega) w v (by rw [hdet_wv]; omega) hw_bd hv hcw_bd hcv
          refine ⟨s * (dd : ℝ) / (A : ℝ), t - s * (B : ℝ) / (A : ℝ),
            div_nonneg (mul_nonneg hs hD_r_pos.le) hA_r_pos.le, ?_, ?_, ?_⟩
          · rw [sub_nonneg, div_le_iff₀ hA_r_pos]; exact hcmp.le
          · rw [hp1]
            have h1 : (A : ℝ) * (s * (dd : ℝ) / (A : ℝ) * (w.1 : ℝ) +
                (t - s * (B : ℝ) / (A : ℝ)) * (v.1 : ℝ)) =
                (A : ℝ) * (s * (u.1 : ℝ) + t * (v.1 : ℝ)) := by
              calc (A : ℝ) * (s * (dd : ℝ) / (A : ℝ) * (w.1 : ℝ) +
                    (t - s * (B : ℝ) / (A : ℝ)) * (v.1 : ℝ))
                  = s * ((dd : ℝ) * (w.1 : ℝ)) + (A : ℝ) * t * (v.1 : ℝ) -
                      s * ((B : ℝ) * (v.1 : ℝ)) := by field_simp [hA_r_pos.ne']; ring
                _ = s * ((A : ℝ) * (u.1 : ℝ) + (B : ℝ) * (v.1 : ℝ)) + (A : ℝ) * t * (v.1 : ℝ) -
                      s * ((B : ℝ) * (v.1 : ℝ)) := by rw [← hw1_r]
                _ = (A : ℝ) * (s * (u.1 : ℝ) + t * (v.1 : ℝ)) := by ring
            exact mul_left_cancel₀ hA_r_pos.ne' h1.symm
          · rw [hp2]
            have h2 : (A : ℝ) * (s * (dd : ℝ) / (A : ℝ) * (w.2 : ℝ) +
                (t - s * (B : ℝ) / (A : ℝ)) * (v.2 : ℝ)) =
                (A : ℝ) * (s * (u.2 : ℝ) + t * (v.2 : ℝ)) := by
              calc (A : ℝ) * (s * (dd : ℝ) / (A : ℝ) * (w.2 : ℝ) +
                    (t - s * (B : ℝ) / (A : ℝ)) * (v.2 : ℝ))
                  = s * ((dd : ℝ) * (w.2 : ℝ)) + (A : ℝ) * t * (v.2 : ℝ) -
                      s * ((B : ℝ) * (v.2 : ℝ)) := by field_simp [hA_r_pos.ne']; ring
                _ = s * ((A : ℝ) * (u.2 : ℝ) + (B : ℝ) * (v.2 : ℝ)) + (A : ℝ) * t * (v.2 : ℝ) -
                      s * ((B : ℝ) * (v.2 : ℝ)) := by rw [← hw2_r]
                _ = (A : ℝ) * (s * (u.2 : ℝ) + t * (v.2 : ℝ)) := by ring
            exact mul_left_cancel₀ hA_r_pos.ne' h2.symm

private lemma proximity_2d_obj {n D g t₀ : ℕ} (hg : 1 ≤ g) (ht₀ : 1 ≤ t₀) (hGtD : g * t₀ ≤ D)
    (b : Fin n → ℤ × ℤ) (bc : ℤ × ℤ)
    (hdet : ∀ j k, ((g * t₀ : ℕ) : ℤ) * |det2 (b j) (b k)| ≤ D)
    (hdetc : ∀ j, (t₀ : ℤ) * |det2 bc (b j)| ≤ D)
    (hrank : ∃ j k, det2 (b j) (b k) ≠ 0)
    (p : ℝ × ℝ)
    (hnonneg : ∀ j, 0 ≤ rdot (b j) p)
    (hiso : ∀ w : ℤ × ℤ, (∀ j, 0 ≤ idot (b j) w ∧ (idot (b j) w : ℝ) < rdot (b j) p + 1) →
      w = (0, 0)) :
    rdot bc p ≤ (D : ℝ) - (g : ℝ) := by
  have hG : 1 ≤ g * t₀ := Nat.mul_pos hg ht₀
  have hgd : (g : ℝ) ≤ D := by
    have : g ≤ D := le_trans (Nat.le_mul_of_pos_right g (by omega : 0 < t₀)) hGtD
    exact_mod_cast this
  by_cases hp0 : p = (0, 0)
  · rw [hp0]; simp only [rdot, mul_zero, add_zero]; linarith
  by_cases hbdry : ∃ j₀, b j₀ ≠ (0, 0) ∧ rdot (b j₀) p = 0
  · obtain ⟨j₀, hbj₀_ne, hdot0⟩ := hbdry
    let r₀ : ℤ × ℤ := (-(b j₀).2, (b j₀).1)
    have hr₀_ne : r₀ ≠ (0, 0) := by
      intro h; apply hbj₀_ne; ext
      · exact congrArg Prod.snd h
      · have := congrArg Prod.fst h; dsimp [r₀] at this; omega
    have hex_t : ∃ t : ℝ, p.1 = t * (r₀.1 : ℝ) ∧ p.2 = t * (r₀.2 : ℝ) := by
      by_cases h1 : (b j₀).1 ≠ 0
      · have h1r : ((b j₀).1 : ℝ) ≠ 0 := by exact_mod_cast h1
        refine ⟨p.2 / ((b j₀).1 : ℝ), ?_, ?_⟩
        · dsimp [r₀, rdot] at hdot0 ⊢; push_cast; field_simp [h1r]; linarith
        · dsimp [r₀]; field_simp [h1r]
      · push Not at h1
        have h2 : (b j₀).2 ≠ 0 := fun h2 => hbj₀_ne (Prod.ext h1 h2)
        have h2r : ((b j₀).2 : ℝ) ≠ 0 := by exact_mod_cast h2
        refine ⟨-p.1 / ((b j₀).2 : ℝ), ?_, ?_⟩
        · dsimp [r₀]; push_cast; field_simp [h2r]
        · dsimp [r₀, rdot] at hdot0 ⊢
          rw [h1, Int.cast_zero, zero_mul, zero_add] at hdot0
          have hp2 : p.2 = 0 := (mul_eq_zero.mp hdot0).resolve_left h2r
          rw [h1, Int.cast_zero, mul_zero, hp2]
    obtain ⟨t₁, ht1, ht2⟩ := hex_t
    have hr_sgn : ∃ (r : ℤ × ℤ) (t : ℝ), r ≠ (0, 0) ∧ 0 < t ∧
        (∀ j, ((g * t₀ : ℕ) : ℤ) * |idot (b j) r| ≤ D) ∧
        (t₀ : ℤ) * |idot bc r| ≤ D ∧
        p.1 = t * (r.1 : ℝ) ∧ p.2 = t * (r.2 : ℝ) := by
      have ht_ne : t₁ ≠ 0 := by
        intro h; apply hp0; ext <;> simp [ht1, ht2, h]
      by_cases ht_pos : 0 < t₁
      · refine ⟨r₀, t₁, hr₀_ne, ht_pos, fun j => ?_, ?_, ht1, ht2⟩
        · have : idot (b j) r₀ = -det2 (b j) (b j₀) := by dsimp [idot, det2, r₀]; ring
          rw [this, abs_neg]; exact hdet j j₀
        · have : idot bc r₀ = -det2 bc (b j₀) := by dsimp [idot, det2, r₀]; ring
          rw [this, abs_neg]; exact hdetc j₀
      · refine ⟨(-r₀.1, -r₀.2), -t₁, ?_, by linarith [lt_of_le_of_ne (le_of_not_gt ht_pos) ht_ne],
          fun j => ?_, ?_, ?_, ?_⟩
        · intro h; apply hr₀_ne; ext
          · have := congrArg Prod.fst h; dsimp at this; omega
          · have := congrArg Prod.snd h; dsimp at this; omega
        · have : idot (b j) (-r₀.1, -r₀.2) = det2 (b j) (b j₀) := by dsimp [idot, det2, r₀]; ring
          rw [this]; exact hdet j j₀
        · have : idot bc (-r₀.1, -r₀.2) = det2 bc (b j₀) := by dsimp [idot, det2, r₀]; ring
          rw [this]; exact hdetc j₀
        · rw [ht1]; push_cast; ring
        · rw [ht2]; push_cast; ring
    obtain ⟨r, t, hr_ne, ht_pos, hr_abs, hrc_abs, hp1, hp2⟩ := hr_sgn
    apply proximity_1d_obj hg ht₀ hGtD b bc p hiso r hr_ne _ hrc_abs t ht_pos.le ⟨hp1, hp2⟩
    intro j
    have hdot_j : rdot (b j) p = t * (idot (b j) r : ℝ) := by
      dsimp [rdot, idot]; rw [hp1, hp2]; push_cast; ring
    have hnn_r : (0 : ℝ) ≤ (idot (b j) r : ℝ) := by
      have := hnonneg j; rw [hdot_j] at this; nlinarith
    have hnn_z : 0 ≤ idot (b j) r := by exact_mod_cast hnn_r
    refine ⟨hnn_z, ?_⟩
    rw [← abs_of_nonneg hnn_z]; exact hr_abs j
  · push Not at hbdry
    have hstrict : ∀ j, b j ≠ (0, 0) → 0 < rdot (b j) p := fun j hj =>
      lt_of_le_of_ne (hnonneg j) (Ne.symm (hbdry j hj))
    let S : Finset (Fin n) := Finset.univ.filter (fun j => b j ≠ (0, 0))
    have hS_ne : S.Nonempty := by
      obtain ⟨j, k, hjk⟩ := hrank
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
      intro h0; rw [h0] at hjk; simp [det2] at hjk
    let μ : Fin n → ℝ := fun j =>
      (-((b j).1 : ℝ) * p.2 + ((b j).2 : ℝ) * p.1) / rdot (b j) p
    obtain ⟨j₁, hj₁_mem, hj₁_max⟩ := Finset.exists_max_image S μ hS_ne
    obtain ⟨j₂, hj₂_mem, hj₂_min⟩ := Finset.exists_min_image S μ hS_ne
    have hnorm_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by
      by_contra hle; push Not at hle
      have h1 : p.1 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      have h2 : p.2 = 0 := by nlinarith [sq_nonneg p.1, sq_nonneg p.2]
      exact hp0 (Prod.ext h1 h2)
    have hdet_μ : ∀ j k, j ∈ S → k ∈ S →
        (det2 (b j) (b k) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) =
        rdot (b j) p * rdot (b k) p * (μ k - μ j) := by
      intro j k hj hk
      have hjp : 0 < rdot (b j) p := hstrict j (Finset.mem_filter.mp hj).2
      have hkp : 0 < rdot (b k) p := hstrict k (Finset.mem_filter.mp hk).2
      dsimp [μ, det2]
      have hmul : rdot (b j) p * rdot (b k) p *
          ((-((b k).1 : ℝ) * p.2 + ((b k).2 : ℝ) * p.1) / rdot (b k) p -
           (-((b j).1 : ℝ) * p.2 + ((b j).2 : ℝ) * p.1) / rdot (b j) p) =
          rdot (b j) p * (-((b k).1 : ℝ) * p.2 + ((b k).2 : ℝ) * p.1) -
          rdot (b k) p * (-((b j).1 : ℝ) * p.2 + ((b j).2 : ℝ) * p.1) := by
        field_simp [hjp.ne', hkp.ne']
      rw [hmul]; dsimp [rdot]; push_cast; ring
    let r₁ : ℤ × ℤ := ((b j₁).2, -(b j₁).1)
    let r₂ : ℤ × ℤ := (-(b j₂).2, (b j₂).1)
    have hr₁_bd : ∀ j, 0 ≤ idot (b j) r₁ ∧ ((g * t₀ : ℕ) : ℤ) * idot (b j) r₁ ≤ D := by
      intro j
      have hid : idot (b j) r₁ = det2 (b j) (b j₁) := by dsimp [idot, det2, r₁]; ring
      rw [hid]
      have hnn : 0 ≤ det2 (b j) (b j₁) := by
        by_cases hj : b j = (0, 0)
        · rw [hj]; simp [det2]
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hjp := hstrict j hj
          have hj₁p := hstrict j₁ (Finset.mem_filter.mp hj₁_mem).2
          have hμ := hj₁_max j hjS
          have heq := hdet_μ j j₁ hjS hj₁_mem
          have hprod : 0 ≤ (det2 (b j) (b j₁) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by
            rw [heq]; exact mul_nonneg (mul_nonneg hjp.le hj₁p.le) (sub_nonneg.mpr hμ)
          have hnn_r : (0 : ℝ) ≤ (det2 (b j) (b j₁) : ℝ) :=
            nonneg_of_mul_nonneg_left hprod hnorm_pos
          exact_mod_cast hnn_r
      refine ⟨hnn, ?_⟩
      rw [← abs_of_nonneg hnn]; exact hdet j j₁
    have hr₂_bd : ∀ j, 0 ≤ idot (b j) r₂ ∧ ((g * t₀ : ℕ) : ℤ) * idot (b j) r₂ ≤ D := by
      intro j
      have hid : idot (b j) r₂ = det2 (b j₂) (b j) := by dsimp [idot, det2, r₂]; ring
      rw [hid]
      have hnn : 0 ≤ det2 (b j₂) (b j) := by
        by_cases hj : b j = (0, 0)
        · rw [hj]; simp [det2]
        · have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
          have hjp := hstrict j hj
          have hj₂p := hstrict j₂ (Finset.mem_filter.mp hj₂_mem).2
          have hμ := hj₂_min j hjS
          have heq := hdet_μ j₂ j hj₂_mem hjS
          have hprod : 0 ≤ (det2 (b j₂) (b j) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by
            rw [heq]; exact mul_nonneg (mul_nonneg hj₂p.le hjp.le) (sub_nonneg.mpr hμ)
          have hnn_r : (0 : ℝ) ≤ (det2 (b j₂) (b j) : ℝ) :=
            nonneg_of_mul_nonneg_left hprod hnorm_pos
          exact_mod_cast hnn_r
      refine ⟨hnn, ?_⟩
      rw [← abs_of_nonneg hnn]; exact hdet j₂ j
    have hcr₁_bd : (t₀ : ℤ) * |idot bc r₁| ≤ D := by
      have hid : idot bc r₁ = det2 bc (b j₁) := by dsimp [idot, det2, r₁]; ring
      rw [hid]; exact hdetc j₁
    have hcr₂_bd : (t₀ : ℤ) * |idot bc r₂| ≤ D := by
      have hid : idot bc r₂ = -det2 bc (b j₂) := by dsimp [idot, det2, r₂]; ring
      rw [hid, abs_neg]; exact hdetc j₂
    have hdet_r : det2 r₁ r₂ = det2 (b j₂) (b j₁) := by dsimp [det2, r₁, r₂]; ring
    have hdet_r_pos : 0 < det2 r₁ r₂ := by
      rw [hdet_r]
      have hμ_lt : μ j₂ < μ j₁ := by
        obtain ⟨j, k, hjk⟩ := hrank
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h0 => by
          rw [h0] at hjk; simp [det2] at hjk⟩
        have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, fun h0 => by
          rw [h0] at hjk; simp [det2] at hjk⟩
        have heq := hdet_μ j k hjS hkS
        have hne : μ j ≠ μ k := by
          intro h; rw [h, sub_self, mul_zero] at heq
          have : (det2 (b j) (b k) : ℝ) = 0 := (mul_eq_zero.mp heq).resolve_right hnorm_pos.ne'
          exact hjk (by exact_mod_cast this)
        have h1 := hj₂_min j hjS
        have h2 := hj₁_max j hjS
        have h3 := hj₂_min k hkS
        have h4 := hj₁_max k hkS
        rcases lt_or_gt_of_ne hne with hlt | hgt <;> linarith
      have hj₁p := hstrict j₁ (Finset.mem_filter.mp hj₁_mem).2
      have hj₂p := hstrict j₂ (Finset.mem_filter.mp hj₂_mem).2
      have heq := hdet_μ j₂ j₁ hj₂_mem hj₁_mem
      have hprod : 0 < (det2 (b j₂) (b j₁) : ℝ) * (p.1 ^ 2 + p.2 ^ 2) := by
        rw [heq]; exact mul_pos (mul_pos hj₂p hj₁p) (sub_pos.mpr hμ_lt)
      have hpos : (0 : ℝ) < (det2 (b j₂) (b j₁) : ℝ) :=
        pos_of_mul_pos_left hprod hnorm_pos.le
      exact_mod_cast hpos
    have hp_cone : ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧
        p.1 = s * (r₁.1 : ℝ) + t * (r₂.1 : ℝ) ∧ p.2 = s * (r₁.2 : ℝ) + t * (r₂.2 : ℝ) := by
      have hj₁p := hstrict j₁ (Finset.mem_filter.mp hj₁_mem).2
      have hj₂p := hstrict j₂ (Finset.mem_filter.mp hj₂_mem).2
      have hDr_pos : (0 : ℝ) < (det2 r₁ r₂ : ℝ) := by exact_mod_cast hdet_r_pos
      refine ⟨rdot (b j₂) p / (det2 r₁ r₂ : ℝ), rdot (b j₁) p / (det2 r₁ r₂ : ℝ),
        div_nonneg hj₂p.le hDr_pos.le, div_nonneg hj₁p.le hDr_pos.le, ?_, ?_⟩
      · have hmul : (det2 r₁ r₂ : ℝ) * p.1 =
            rdot (b j₂) p * (r₁.1 : ℝ) + rdot (b j₁) p * (r₂.1 : ℝ) := by
          rw [hdet_r]; dsimp [rdot, det2, r₁, r₂]; push_cast; ring
        have : (det2 r₁ r₂ : ℝ) * (rdot (b j₂) p / (det2 r₁ r₂ : ℝ) * (r₁.1 : ℝ) +
            rdot (b j₁) p / (det2 r₁ r₂ : ℝ) * (r₂.1 : ℝ)) = (det2 r₁ r₂ : ℝ) * p.1 := by
          rw [hmul]; field_simp [hDr_pos.ne']
        exact (mul_left_cancel₀ hDr_pos.ne' this).symm
      · have hmul : (det2 r₁ r₂ : ℝ) * p.2 =
            rdot (b j₂) p * (r₁.2 : ℝ) + rdot (b j₁) p * (r₂.2 : ℝ) := by
          rw [hdet_r]; dsimp [rdot, det2, r₁, r₂]; push_cast; ring
        have : (det2 r₁ r₂ : ℝ) * (rdot (b j₂) p / (det2 r₁ r₂ : ℝ) * (r₁.2 : ℝ) +
            rdot (b j₁) p / (det2 r₁ r₂ : ℝ) * (r₂.2 : ℝ)) = (det2 r₁ r₂ : ℝ) * p.2 := by
          rw [hmul]; field_simp [hDr_pos.ne']
        exact (mul_left_cancel₀ hDr_pos.ne' this).symm
    rcases unimodular_cone_descent_obj (D := D) (G := g * t₀) (t₀ := t₀) hG ht₀ b bc p
        (det2 r₁ r₂).toNat (by omega) r₁ r₂ (by omega)
        hr₁_bd hr₂_bd hcr₁_bd hcr₂_bd hp_cone with
      ⟨w, hw_ne, hw_bd, hcw_bd, t, ht, hp1, hp2⟩ |
      ⟨e₁, e₂, he_det, he₁_bd, he₂_bd, hce₁_bd, hce₂_bd, α, β, hα, hβ, hp1, hp2⟩
    · exact proximity_1d_obj hg ht₀ hGtD b bc p hiso w hw_ne hw_bd hcw_bd t ht ⟨hp1, hp2⟩
    · let a : Fin n → ℤ := fun j => idot (b j) e₁
      let c : Fin n → ℤ := fun j => idot (b j) e₂
      let ac : ℤ := idot bc e₁
      let cc : ℤ := idot bc e₂
      have hdot_ac : ∀ j, rdot (b j) p = (a j : ℝ) * α + (c j : ℝ) * β := by
        intro j; dsimp [rdot, a, c, idot]; rw [hp1, hp2]; push_cast; ring
      have hdot_c : rdot bc p = (ac : ℝ) * α + (cc : ℝ) * β := by
        dsimp [rdot, ac, cc, idot]; rw [hp1, hp2]; push_cast; ring
      have hdet_ac : ∀ j k, ((g * t₀ : ℕ) : ℤ) * |a j * c k - c j * a k| ≤ D := by
        intro j k
        have hid : a j * c k - c j * a k = det2 (b j) (b k) * det2 e₁ e₂ := by
          dsimp [a, c, idot, det2]; ring
        rw [hid, he_det, mul_one]; exact hdet j k
      have hdet_c_ac : ∀ j, (t₀ : ℤ) * |ac * c j - cc * a j| ≤ D := by
        intro j
        have hid : ac * c j - cc * a j = det2 bc (b j) * det2 e₁ e₂ := by
          dsimp [a, c, ac, cc, idot, det2]; ring
        rw [hid, he_det, mul_one]; exact hdetc j
      have he₁_ne : e₁ ≠ (0, 0) := by
        intro h0; rw [h0] at he_det; simp [det2] at he_det
      have he₂_ne : e₂ ≠ (0, 0) := by
        intro h0; rw [h0] at he_det; simp [det2] at he_det
      have hblock1 : ∃ k₁, (a k₁ : ℝ) * α + (c k₁ : ℝ) * β ≤ (a k₁ : ℝ) - 1 := by
        have hnot : ¬ (∀ j, 0 ≤ idot (b j) e₁ ∧ (idot (b j) e₁ : ℝ) < rdot (b j) p + 1) :=
          fun h => he₁_ne (hiso e₁ h)
        push Not at hnot
        obtain ⟨k₁, hk₁⟩ := hnot
        have := hk₁ (he₁_bd k₁).1
        rw [hdot_ac k₁] at this
        exact ⟨k₁, by dsimp [a]; linarith⟩
      have hblock2 : ∃ k₂, (a k₂ : ℝ) * α + (c k₂ : ℝ) * β ≤ (c k₂ : ℝ) - 1 := by
        have hnot : ¬ (∀ j, 0 ≤ idot (b j) e₂ ∧ (idot (b j) e₂ : ℝ) < rdot (b j) p + 1) :=
          fun h => he₂_ne (hiso e₂ h)
        push Not at hnot
        obtain ⟨k₂, hk₂⟩ := hnot
        have := hk₂ (he₂_bd k₂).1
        rw [hdot_ac k₂] at this
        exact ⟨k₂, by dsimp [c]; linarith⟩
      obtain ⟨k₁, hk₁⟩ := hblock1
      obtain ⟨k₂, hk₂⟩ := hblock2
      have ha₁_lo : 1 ≤ a k₁ := by
        have hnn : (0 : ℝ) ≤ (a k₁ : ℝ) * α + (c k₁ : ℝ) * β := by
          rw [← hdot_ac k₁]; exact hnonneg k₁
        have : (1 : ℝ) ≤ (a k₁ : ℝ) := by linarith
        exact_mod_cast this
      have hc₂_lo : 1 ≤ c k₂ := by
        have hnn : (0 : ℝ) ≤ (a k₂ : ℝ) * α + (c k₂ : ℝ) * β := by
          rw [← hdot_ac k₂]; exact hnonneg k₂
        have : (1 : ℝ) ≤ (c k₂ : ℝ) := by linarith
        exact_mod_cast this
      have hAc_hi : (t₀ : ℤ) * ac ≤ D :=
        (mul_le_mul_of_nonneg_left (le_abs_self ac) (by omega : (0 : ℤ) ≤ t₀)).trans hce₁_bd
      have hCc_hi : (t₀ : ℤ) * cc ≤ D :=
        (mul_le_mul_of_nonneg_left (le_abs_self cc) (by omega : (0 : ℤ) ≤ t₀)).trans hce₂_bd
      have hdet1' : |((t₀ : ℤ) * ac) * c k₁ - ((t₀ : ℤ) * cc) * a k₁| ≤ D := by
        have : ((t₀ : ℤ) * ac) * c k₁ - ((t₀ : ℤ) * cc) * a k₁ = (t₀ : ℤ) * (ac * c k₁ - cc * a k₁) := by ring
        rw [this, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ t₀)]
        exact hdet_c_ac k₁
      have hdet2' : |((t₀ : ℤ) * ac) * c k₂ - ((t₀ : ℤ) * cc) * a k₂| ≤ D := by
        have : ((t₀ : ℤ) * ac) * c k₂ - ((t₀ : ℤ) * cc) * a k₂ = (t₀ : ℤ) * (ac * c k₂ - cc * a k₂) := by ring
        rw [this, abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ t₀)]
        exact hdet_c_ac k₂
      have hcov := two_point_cover_scaled (Δ := D) (G := g * t₀) hG hGtD hα hβ
        ha₁_lo (he₁_bd k₁).2 (he₂_bd k₁).1
        (he₁_bd k₂).1 hc₂_lo (he₂_bd k₂).2
        hAc_hi hCc_hi
        (hdet_ac k₁ k₂) hdet1' hdet2' hk₁ hk₂
      have ht₀_pos : (0 : ℝ) < t₀ := by exact_mod_cast (by omega : 0 < t₀)
      have ht₀_ge1 : (1 : ℝ) ≤ t₀ := by exact_mod_cast ht₀
      have hD_nn : (0 : ℝ) ≤ D := by positivity
      have hmul : (t₀ : ℝ) * rdot bc p ≤ (t₀ : ℝ) * ((D : ℝ) - (g : ℝ)) := by
        rw [hdot_c]
        have h1 : (t₀ : ℝ) * ((ac : ℝ) * α + (cc : ℝ) * β) =
            (((t₀ : ℤ) * ac : ℤ) : ℝ) * α + (((t₀ : ℤ) * cc : ℤ) : ℝ) * β := by
          push_cast; ring
        rw [h1]
        have hcast : ((g * t₀ : ℕ) : ℝ) = (g : ℝ) * (t₀ : ℝ) := by push_cast; ring
        rw [hcast] at hcov
        nlinarith only [hcov, ht₀_ge1, hD_nn]
      exact le_of_mul_le_mul_left hmul ht₀_pos

/-! ### Part 3: Sign-Reflection Reduction and Helper Equivalences -/

private lemma minor_ne_zero_inj {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℤ}
    {e : Fin m → Fin n} (he : minor A e ≠ 0) : Function.Injective e := by
  intro i₁ i₂ h
  by_contra hne
  apply he
  exact Matrix.det_zero_of_column_eq hne (fun r => by simp [Matrix.submatrix, h])

private lemma reduce_nonneg_obj {r s g D : ℕ}
    (B : Matrix (Fin r) (Fin s) ℤ) (c : Fin s → ℤ)
    (hB_nz : ∃ e, minor B e ≠ 0)
    (hB_bd : ∀ e, (g : ℤ) * |minor B e| ≤ D)
    (hc_bd : ∀ e, |minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D)
    (v : Fin s → ℝ) (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0)
    (hiso : ∀ x : Fin s → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
      (∀ j, ⌊min 0 (v j)⌋ ≤ x j ∧ x j ≤ ⌈max 0 (v j)⌉) → x = 0) :
    ∃ (B' : Matrix (Fin r) (Fin s) ℤ) (c' : Fin s → ℤ) (v' : Fin s → ℝ),
      (∃ e, minor B' e ≠ 0) ∧
      (∀ e, (g : ℤ) * |minor B' e| ≤ D) ∧
      (∀ e, |minor (Matrix.of (Fin.cons c' (fun i => B' i))) e| ≤ D) ∧
      (∀ j, 0 ≤ v' j) ∧
      (∑ j, (c' j : ℝ) * v' j = ∑ j, (c j : ℝ) * v j) ∧
      (∀ i, ∑ j, (B' i j : ℝ) * v' j = 0) ∧
      (∀ x : Fin s → ℤ, (∀ i, ∑ j, B' i j * x j = 0) →
        (∀ j, 0 ≤ x j ∧ (x j : ℝ) < v' j + 1) → x = 0) := by
  let sgn : Fin s → ℤ := fun j => if 0 ≤ v j then 1 else -1
  have hs_sq : ∀ j, sgn j * sgn j = 1 := by
    intro j; dsimp [sgn]; split_ifs <;> norm_num
  have hs_abs : ∀ j, |sgn j| = 1 := by
    intro j; dsimp [sgn]; split_ifs <;> norm_num
  let B' : Matrix (Fin r) (Fin s) ℤ := fun i j => B i j * sgn j
  let c' : Fin s → ℤ := fun j => c j * sgn j
  let v' : Fin s → ℝ := fun j => (sgn j : ℝ) * v j
  have hminorB : ∀ e, |minor B' e| = |minor B e| := by
    intro e
    have hmul : B'.submatrix id e = (B.submatrix id e) * Matrix.diagonal (fun k => sgn (e k)) := by
      ext i k; simp [Matrix.mul_diagonal]; rfl
    have hdet : minor B' e = minor B e * ∏ k, sgn (e k) := by
      dsimp [minor]; rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
    rw [hdet, abs_mul]
    have hprod : |∏ k : Fin r, sgn (e k)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun k _ => hs_abs (e k))
    rw [hprod, mul_one]
  have hminorC : ∀ e, |minor (Matrix.of (Fin.cons c' (fun i => B' i))) e| =
      |minor (Matrix.of (Fin.cons c (fun i => B i))) e| := by
    intro e
    have hmul : (Matrix.of (Fin.cons c' (fun i => B' i))).submatrix id e =
        ((Matrix.of (Fin.cons c (fun i => B i))).submatrix id e) *
          Matrix.diagonal (fun k => sgn (e k)) := by
      ext i k
      simp only [Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simp [Matrix.of_apply, c']
      · simp [Matrix.of_apply, B']
    have hdet : minor (Matrix.of (Fin.cons c' (fun i => B' i))) e =
        minor (Matrix.of (Fin.cons c (fun i => B i))) e * ∏ k, sgn (e k) := by
      dsimp [minor]; rw [hmul, Matrix.det_mul, Matrix.det_diagonal]
    rw [hdet, abs_mul]
    have hprod : |∏ k : Fin (r + 1), sgn (e k)| = 1 := by
      rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun k _ => hs_abs (e k))
    rw [hprod, mul_one]
  refine ⟨B', c', v', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨e, he⟩ := hB_nz
    refine ⟨e, ?_⟩
    intro h0; apply he
    have := hminorB e; rw [h0, abs_zero] at this
    exact abs_eq_zero.mp this.symm
  · intro e; rw [hminorB e]; exact hB_bd e
  · intro e; rw [hminorC e]; exact hc_bd e
  · intro j; dsimp [v', sgn]; split_ifs with h
    · simp only [Int.cast_one, one_mul]; exact h
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]; linarith
  · apply Finset.sum_congr rfl
    intro j _
    dsimp [c', v']
    have hsr : (sgn j : ℝ) * (sgn j : ℝ) = 1 := by exact_mod_cast hs_sq j
    push_cast
    calc (c j : ℝ) * (sgn j : ℝ) * ((sgn j : ℝ) * v j)
        = (c j : ℝ) * ((sgn j : ℝ) * (sgn j : ℝ)) * v j := by ring
      _ = (c j : ℝ) * v j := by rw [hsr, mul_one]
  · intro i
    have : ∀ j, (B' i j : ℝ) * v' j = (B i j : ℝ) * v j := by
      intro j; dsimp [B', v']
      have hsr : (sgn j : ℝ) * (sgn j : ℝ) = 1 := by exact_mod_cast hs_sq j
      push_cast
      calc (B i j : ℝ) * (sgn j : ℝ) * ((sgn j : ℝ) * v j)
          = (B i j : ℝ) * ((sgn j : ℝ) * (sgn j : ℝ)) * v j := by ring
        _ = (B i j : ℝ) * v j := by rw [hsr, mul_one]
    simp_rw [this]; exact hv i
  · intro x hx hbox
    let x₀ : Fin s → ℤ := fun j => sgn j * x j
    have hx₀_ker : ∀ i, ∑ j, B i j * x₀ j = 0 := by
      intro i
      have : ∀ j, B i j * x₀ j = B' i j * x j := by intro j; dsimp [B', x₀]; ring
      simp_rw [this]; exact hx i
    have hx₀_box : ∀ j, ⌊min 0 (v j)⌋ ≤ x₀ j ∧ x₀ j ≤ ⌈max 0 (v j)⌉ := by
      intro j
      have hbj := hbox j
      dsimp [x₀, v', sgn] at hbj ⊢
      split_ifs at hbj ⊢ with h
      · rw [min_eq_left h, max_eq_right h, Int.floor_zero]
        simp only [one_mul, Int.cast_one] at hbj ⊢
        exact ⟨hbj.1, le_ceil_iff_lt_add_one.mpr hbj.2⟩
      · push Not at h
        rw [min_eq_right h.le, max_eq_left h.le, Int.ceil_zero]
        simp only [neg_one_mul, Int.cast_neg, Int.cast_one] at hbj ⊢
        constructor
        · by_contra hlt; push Not at hlt
          have h1 : -x j + 1 ≤ ⌊v j⌋ := by omega
          have h2 : ((-x j + 1 : ℤ) : ℝ) ≤ (⌊v j⌋ : ℝ) := by exact_mod_cast h1
          have h3 : (⌊v j⌋ : ℝ) ≤ v j := Int.floor_le (v j)
          push_cast at h2; linarith [hbj.2, h2, h3]
        · omega
    have hx₀_zero := hiso x₀ hx₀_ker hx₀_box
    funext j
    have hj : sgn j * x j = 0 := congrFun hx₀_zero j
    have hmul : sgn j * (sgn j * x j) = 0 := by rw [hj, mul_zero]
    rw [← mul_assoc, hs_sq j, one_mul] at hmul
    exact hmul

private lemma equiv_of_inj_miss_two {m : ℕ} {e : Fin m → Fin (m + 2)}
    (he : Function.Injective e) {j k : Fin (m + 2)} (hjk : j ≠ k)
    (hj : ∀ r, e r ≠ j) (hk : ∀ r, e r ≠ k) :
    ∃ ψ : Fin m ⊕ Fin 2 ≃ Fin (m + 2),
      (∀ r, ψ (Sum.inl r) = e r) ∧ ψ (Sum.inr 0) = j ∧ ψ (Sum.inr 1) = k := by
  let f : Fin m ⊕ Fin 2 → Fin (m + 2) := fun x =>
    match x with
    | Sum.inl r => e r
    | Sum.inr 0 => j
    | Sum.inr 1 => k
  have hf_inj : Function.Injective f := by
    rintro (r₁ | a₁) (r₂ | a₂) h
    · exact congrArg Sum.inl (he h)
    · fin_cases a₂
      · exact (hj r₁ h).elim
      · exact (hk r₁ h).elim
    · fin_cases a₁
      · exact (hj r₂ h.symm).elim
      · exact (hk r₂ h.symm).elim
    · fin_cases a₁ <;> fin_cases a₂
      · rfl
      · exact (hjk h).elim
      · exact (hjk h.symm).elim
      · rfl
  have hf_bij : Function.Bijective f := by
    have hcard : Fintype.card (Fin m ⊕ Fin 2) = Fintype.card (Fin (m + 2)) := by simp
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun _ => rfl, rfl, rfl⟩

private lemma exists_miss_two_of_inj {m : ℕ} {e : Fin m → Fin (m + 2)}
    (he : Function.Injective e) :
    ∃ j k : Fin (m + 2), j ≠ k ∧ (∀ r, e r ≠ j) ∧ (∀ r, e r ≠ k) := by
  let S : Finset (Fin (m + 2)) := Finset.univ \ Finset.univ.image e
  have hcard : S.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨j, k, hjk, hS⟩ := Finset.card_eq_two.mp hcard
  refine ⟨j, k, hjk, fun r hr => ?_, fun r hr => ?_⟩
  · have hjS : j ∈ S := by rw [hS]; simp
    exact (Finset.mem_sdiff.mp hjS).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
  · have hkS : k ∈ S := by rw [hS]; simp
    exact (Finset.mem_sdiff.mp hkS).2 (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)

private lemma exists_inj_miss_two {m : ℕ} {j k : Fin (m + 2)} (hjk : j ≠ k) :
    ∃ e : Fin m → Fin (m + 2), Function.Injective e ∧ (∀ r, e r ≠ j) ∧ (∀ r, e r ≠ k) := by
  let S : Finset (Fin (m + 2)) := (Finset.univ.erase j).erase k
  have hcard : S.card = m := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    omega
  let eqv : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  refine ⟨fun r => (eqv r).1, fun r₁ r₂ h => eqv.injective (Subtype.ext h), fun r => ?_, fun r => ?_⟩
  · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (eqv r).2).2).1
  · exact (Finset.mem_erase.mp (eqv r).2).1

private lemma equiv_miss_one {m : ℕ} (j : Fin (m + 2)) :
    ∃ ψ : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2),
      (∀ k, ψ (Sum.inl k) = j.succAbove k) ∧ ψ (Sum.inr 0) = j := by
  let f : Fin (m + 1) ⊕ Fin 1 → Fin (m + 2) := fun x =>
    match x with
    | Sum.inl k => j.succAbove k
    | Sum.inr _ => j
  have hf_inj : Function.Injective f := by
    rintro (k₁ | a₁) (k₂ | a₂) h
    · exact congrArg Sum.inl (Fin.succAbove_right_injective h)
    · exact (Fin.succAbove_ne j k₁ h).elim
    · exact (Fin.succAbove_ne j k₂ h.symm).elim
    · fin_cases a₁; fin_cases a₂; rfl
  have hf_bij : Function.Bijective f := by
    have hcard : Fintype.card (Fin (m + 1) ⊕ Fin 1) = Fintype.card (Fin (m + 2)) := by simp
    exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun _ => rfl, rfl⟩

private def reindexRows (r : ℕ) : Fin (r + 1) ⊕ Fin 1 ≃ Fin r ⊕ Fin 2 where
  toFun
    | Sum.inl k => Fin.cases (Sum.inr 0) Sum.inl k
    | Sum.inr _ => Sum.inr 1
  invFun
    | Sum.inl i => Sum.inl i.succ
    | Sum.inr 0 => Sum.inl 0
    | Sum.inr 1 => Sum.inr 0
  left_inv x := by
    rcases x with k | a
    · refine Fin.cases ?_ (fun i => ?_) k <;> rfl
    · fin_cases a; rfl
  right_inv x := by
    rcases x with i | a
    · rfl
    · fin_cases a <;> rfl

/-! ### Part 4: Main Planar-Kernel Proof (`s = r + 2`) -/

private lemma case_planar_obj {r g D : ℕ}
    (hg : 0 < g)
    (B : Matrix (Fin r) (Fin (r + 2)) ℤ) (c : Fin (r + 2) → ℤ)
    (hB_nz : ∃ e, minor B e ≠ 0)
    (hB_bd : ∀ e, (g : ℤ) * |minor B e| ≤ D)
    (hc_bd : ∀ e, |minor (Matrix.of (Fin.cons c (fun i => B i))) e| ≤ D)
    (v : Fin (r + 2) → ℝ)
    (hv_nn : ∀ j, 0 ≤ v j)
    (hv : ∀ i, ∑ j, (B i j : ℝ) * v j = 0)
    (hiso : ∀ x : Fin (r + 2) → ℤ, (∀ i, ∑ j, B i j * x j = 0) →
      (∀ j, 0 ≤ x j ∧ (x j : ℝ) < v j + 1) → x = 0) :
    (∑ j, (c j : ℝ) * v j) ≤ (D : ℝ) - (g : ℝ) := by
  obtain ⟨e₀, he₀⟩ := hB_nz
  have he₀_inj := minor_ne_zero_inj he₀
  obtain ⟨p, q, hpq, hp_not, hq_not⟩ := exists_miss_two_of_inj he₀_inj
  obtain ⟨ψ₀, hψ₀_l, hψ₀_0, hψ₀_1⟩ := equiv_of_inj_miss_two he₀_inj hpq hp_not hq_not
  let B₀ : Matrix (Fin r) (Fin r) ℤ := B.submatrix id e₀
  let d₀ : ℤ := B₀.det
  have hd₀_ne : d₀ ≠ 0 := he₀
  have hker_zero_ℝ : ∀ z : Fin (r + 2) → ℝ,
      (∀ i, ∑ j, (B i j : ℝ) * z j = 0) → z p = 0 → z q = 0 → z = 0 := by
    intro z hz hzp hzq
    let B₀_ℝ : Matrix (Fin r) (Fin r) ℝ := B₀.map (Int.castRingHom ℝ)
    have hB₀_det : B₀_ℝ.det ≠ 0 := by
      have : B₀_ℝ.det = (d₀ : ℝ) := by
        simpa [B₀_ℝ, d₀] using ((Int.castRingHom ℝ).map_det B₀).symm
      rw [this]; exact_mod_cast hd₀_ne
    have hmul : B₀_ℝ *ᵥ (z ∘ e₀) = 0 := by
      ext i
      have hi := hz i
      rw [← Equiv.sum_comp ψ₀, Fintype.sum_sum_type, Fin.sum_univ_two] at hi
      simp only [hψ₀_l, hψ₀_0, hψ₀_1, hzp, hzq, mul_zero, add_zero] at hi
      simpa [B₀_ℝ, B₀, Matrix.mulVec, dotProduct] using hi
    have hze : z ∘ e₀ = 0 := by
      have h1 := congrArg (B₀_ℝ.adjugate *ᵥ ·) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left hB₀_det
    funext j
    rcases (ψ₀.surjective j) with ⟨i | a, rfl⟩
    · rw [hψ₀_l]; exact congrFun hze i
    · fin_cases a
      · change z (ψ₀ (Sum.inr 0)) = 0; rw [hψ₀_0]; exact hzp
      · change z (ψ₀ (Sum.inr 1)) = 0; rw [hψ₀_1]; exact hzq
  have hker_zero_ℤ : ∀ w : Fin (r + 2) → ℤ,
      (∀ i, ∑ j, B i j * w j = 0) → w p = 0 → w q = 0 → w = 0 := by
    intro w hw hwp hwq
    have hz := hker_zero_ℝ (fun j => (w j : ℝ)) (fun i => by exact_mod_cast hw i)
      (by exact_mod_cast hwp) (by exact_mod_cast hwq)
    funext j
    have hj : (w j : ℝ) = 0 := congrFun hz j
    exact_mod_cast hj
  have hex_w₁ : ∃ w : Fin (r + 2) → ℤ, (∀ i, ∑ j, B i j * w j = 0) ∧ w p = d₀ ∧ w q = 0 := by
    let col_p : Fin r → ℤ := fun i => B i p
    let x : Fin r → ℤ := -(B₀.adjugate *ᵥ col_p)
    let w : Fin (r + 2) → ℤ := fun j =>
      match ψ₀.symm j with
      | Sum.inl i => x i
      | Sum.inr 0 => d₀
      | Sum.inr 1 => 0
    have hwp : w p = d₀ := by dsimp [w]; rw [← hψ₀_0, Equiv.symm_apply_apply]
    have hwq : w q = 0 := by dsimp [w]; rw [← hψ₀_1, Equiv.symm_apply_apply]
    have hwe : ∀ i, w (e₀ i) = x i := by intro i; dsimp [w]; rw [← hψ₀_l, Equiv.symm_apply_apply]
    refine ⟨w, fun i => ?_, hwp, hwq⟩
    rw [← Equiv.sum_comp ψ₀, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [hψ₀_l, hψ₀_0, hψ₀_1, hwe, hwp, hwq, mul_zero, add_zero]
    have hBx : (B₀ *ᵥ x) i = -(d₀ * B i p) := by
      dsimp [x]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      simp [col_p, d₀]
    have hsum : ∑ k : Fin r, B i (e₀ k) * x k = (B₀ *ᵥ x) i := rfl
    rw [hsum, hBx]; ring
  have hex_w₂ : ∃ w : Fin (r + 2) → ℤ, (∀ i, ∑ j, B i j * w j = 0) ∧ w p = 0 ∧ w q = d₀ := by
    let col_q : Fin r → ℤ := fun i => B i q
    let x : Fin r → ℤ := -(B₀.adjugate *ᵥ col_q)
    let w : Fin (r + 2) → ℤ := fun j =>
      match ψ₀.symm j with
      | Sum.inl i => x i
      | Sum.inr 0 => 0
      | Sum.inr 1 => d₀
    have hwp : w p = 0 := by dsimp [w]; rw [← hψ₀_0, Equiv.symm_apply_apply]
    have hwq : w q = d₀ := by dsimp [w]; rw [← hψ₀_1, Equiv.symm_apply_apply]
    have hwe : ∀ i, w (e₀ i) = x i := by intro i; dsimp [w]; rw [← hψ₀_l, Equiv.symm_apply_apply]
    refine ⟨w, fun i => ?_, hwp, hwq⟩
    rw [← Equiv.sum_comp ψ₀, Fintype.sum_sum_type, Fin.sum_univ_two]
    simp only [hψ₀_l, hψ₀_0, hψ₀_1, hwe, hwp, hwq, mul_zero, zero_add]
    have hBx : (B₀ *ᵥ x) i = -(d₀ * B i q) := by
      dsimp [x]
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      simp [col_q, d₀]
    have hsum : ∑ k : Fin r, B i (e₀ k) * x k = (B₀ *ᵥ x) i := rfl
    rw [hsum, hBx]; ring
  classical
  have hex_x₀ : ∃ k : ℕ, 0 < k ∧ ∃ w : Fin (r + 2) → ℤ,
      (∀ i, ∑ j, B i j * w j = 0) ∧ w p = (k : ℤ) ∧ w q = 0 := by
    obtain ⟨w, hw, hwp, hwq⟩ := hex_w₁
    by_cases hpos : 0 < d₀
    · exact ⟨d₀.natAbs, Int.natAbs_pos.mpr hd₀_ne, w, hw, by rw [hwp]; omega, hwq⟩
    · refine ⟨d₀.natAbs, Int.natAbs_pos.mpr hd₀_ne, fun j => -w j, fun i => ?_, ?_, ?_⟩
      · simp_rw [mul_neg, Finset.sum_neg_distrib, hw i, neg_zero]
      · dsimp; rw [hwp]; omega
      · dsimp; rw [hwq, neg_zero]
  let x₀ : ℕ := Nat.find hex_x₀
  have hx₀_spec := Nat.find_spec hex_x₀
  have hx₀_pos : 0 < x₀ := hx₀_spec.1
  obtain ⟨u, hu_ker, hup, huq⟩ := hx₀_spec.2
  have hex_y₀ : ∃ k : ℕ, 0 < k ∧ ∃ w : Fin (r + 2) → ℤ,
      (∀ i, ∑ j, B i j * w j = 0) ∧ w q = (k : ℤ) := by
    obtain ⟨w, hw, _, hwq⟩ := hex_w₂
    by_cases hpos : 0 < d₀
    · exact ⟨d₀.natAbs, Int.natAbs_pos.mpr hd₀_ne, w, hw, by rw [hwq]; omega⟩
    · refine ⟨d₀.natAbs, Int.natAbs_pos.mpr hd₀_ne, fun j => -w j, fun i => ?_, ?_⟩
      · simp_rw [mul_neg, Finset.sum_neg_distrib, hw i, neg_zero]
      · dsimp; rw [hwq]; omega
  let y₀ : ℕ := Nat.find hex_y₀
  have hy₀_spec := Nat.find_spec hex_y₀
  have hy₀_pos : 0 < y₀ := hy₀_spec.1
  obtain ⟨w₂, hw₂_ker, hw₂q⟩ := hy₀_spec.2
  have huw_span : ∀ w : Fin (r + 2) → ℤ, (∀ i, ∑ j, B i j * w j = 0) →
      ∃ a b : ℤ, ∀ j, w j = a * u j + b * w₂ j := by
    intro w hw
    let b : ℤ := w q / (y₀ : ℤ)
    let w' : Fin (r + 2) → ℤ := fun j => w j - b * w₂ j
    have hw'_ker : ∀ i, ∑ j, B i j * w' j = 0 := by
      intro i
      calc ∑ j, B i j * (w j - b * w₂ j)
          = (∑ j, B i j * w j) - b * ∑ j, B i j * w₂ j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hw i, hw₂_ker i, mul_zero, sub_zero]
    have hw'q : w' q = 0 := by
      have hmod : w' q = w q % (y₀ : ℤ) := by
        dsimp [w', b]; rw [hw₂q]
        have := Int.mul_ediv_add_emod (w q) (y₀ : ℤ)
        linarith
      have hnn : 0 ≤ w' q := by rw [hmod]; exact Int.emod_nonneg _ (by omega)
      have hlt : w' q < (y₀ : ℤ) := by rw [hmod]; exact Int.emod_lt_of_pos _ (by omega)
      by_contra hne
      have hmin := Nat.find_min hex_y₀ (show (w' q).toNat < y₀ by omega)
      exact hmin ⟨by omega, w', hw'_ker, by omega⟩
    let a : ℤ := w' p / (x₀ : ℤ)
    let w'' : Fin (r + 2) → ℤ := fun j => w' j - a * u j
    have hw''_ker : ∀ i, ∑ j, B i j * w'' j = 0 := by
      intro i
      calc ∑ j, B i j * (w' j - a * u j)
          = (∑ j, B i j * w' j) - a * ∑ j, B i j * u j := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hw'_ker i, hu_ker i, mul_zero, sub_zero]
    have hw''q : w'' q = 0 := by dsimp [w'']; rw [hw'q, huq, mul_zero, sub_zero]
    have hw''p : w'' p = 0 := by
      have hmod : w'' p = w' p % (x₀ : ℤ) := by
        dsimp [w'', a]; rw [hup]
        have := Int.mul_ediv_add_emod (w' p) (x₀ : ℤ)
        linarith
      have hnn : 0 ≤ w'' p := by rw [hmod]; exact Int.emod_nonneg _ (by omega)
      have hlt : w'' p < (x₀ : ℤ) := by rw [hmod]; exact Int.emod_lt_of_pos _ (by omega)
      by_contra hne
      have hmin := Nat.find_min hex_x₀ (show (w'' p).toNat < x₀ by omega)
      exact hmin ⟨by omega, w'', hw''_ker, by omega, hw''q⟩
    have hw''0 : w'' = 0 := hker_zero_ℤ w'' hw''_ker hw''p hw''q
    refine ⟨a, b, fun j => ?_⟩
    have := congrFun hw''0 j; dsimp [w'', w'] at this; linarith
  have huw_unique : ∀ a b : ℤ, (∀ j, a * u j + b * w₂ j = 0) → a = 0 ∧ b = 0 := by
    intro a b h
    have hq := h q
    rw [huq, mul_zero, zero_add, hw₂q] at hq
    have hb0 : b = 0 := (mul_eq_zero.mp hq).resolve_right (by omega)
    have hp := h p
    rw [hb0, zero_mul, add_zero, hup] at hp
    have ha0 : a = 0 := (mul_eq_zero.mp hp).resolve_right (by omega)
    exact ⟨ha0, hb0⟩
  let δ : Fin (r + 2) → Fin (r + 2) → ℤ := fun j k => u j * w₂ k - u k * w₂ j
  have hδ_pq : δ p q = (x₀ : ℤ) * (y₀ : ℤ) := by dsimp [δ]; rw [hup, huq, hw₂q]; ring
  let N : Matrix (Fin (r + 2)) (Fin r ⊕ Fin 2) ℤ := fun row col =>
    match col with
    | Sum.inl i => if row = e₀ i then 1 else 0
    | Sum.inr 0 => u row
    | Sum.inr 1 => w₂ row
  let detN : ℤ := (N.submatrix ψ₀ id).det
  have hN_abs : ∀ ψ : Fin r ⊕ Fin 2 ≃ Fin (r + 2), |(N.submatrix ψ id).det| = |detN| := by
    intro ψ
    let σ : Equiv.Perm (Fin r ⊕ Fin 2) := ψ.trans ψ₀.symm
    have hsub : N.submatrix ψ id = (N.submatrix ψ₀ id).submatrix σ id := by
      ext a col; simp [σ, Matrix.submatrix_apply]
    rw [hsub, Matrix.det_permute, abs_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp [detN]
  have hprop : ∀ (e : Fin r → Fin (r + 2)) (he : Function.Injective e)
      (j k : Fin (r + 2)) (hjk : j ≠ k) (hj : ∀ i, e i ≠ j) (hk : ∀ i, e i ≠ k),
      |minor B e| * |detN| = |d₀| * |δ j k| := by
    intro e he j k hjk hj hk
    obtain ⟨ψ, hψ_l, hψ_0, hψ_1⟩ := equiv_of_inj_miss_two he hjk hj hk
    let M : Matrix (Fin r ⊕ Fin 2) (Fin (r + 2)) ℤ := fun row col =>
      match row with
      | Sum.inl i => B i col
      | Sum.inr 0 => if col = j then 1 else 0
      | Sum.inr 1 => if col = k then 1 else 0
    have hMN_eq : M * N = (M.submatrix id ψ) * (N.submatrix ψ id) := by
      ext row col
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      exact (Equiv.sum_comp ψ (fun t => M row t * N t col)).symm
    have hMN_det : (M * N).det = d₀ * δ j k := by
      let C : Matrix (Fin 2) (Fin r) ℤ := fun a i => (M * N) (Sum.inr a) (Sum.inl i)
      let D2 : Matrix (Fin 2) (Fin 2) ℤ := !![u j, w₂ j; u k, w₂ k]
      have hblocks : M * N = Matrix.fromBlocks B₀ 0 C D2 := by
        ext (i | a) (i' | b)
        · change ∑ col, B i col * (if col = e₀ i' then 1 else 0) = B i (e₀ i'); simp
        · fin_cases b
          · change ∑ col, B i col * u col = 0; exact hu_ker i
          · change ∑ col, B i col * w₂ col = 0; exact hw₂_ker i
        · rfl
        · fin_cases a <;> fin_cases b
          · change ∑ col, (if col = j then 1 else 0) * u col = u j; simp
          · change ∑ col, (if col = j then 1 else 0) * w₂ col = w₂ j; simp
          · change ∑ col, (if col = k then 1 else 0) * u col = u k; simp
          · change ∑ col, (if col = k then 1 else 0) * w₂ col = w₂ k; simp
      rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
      simp only [D2, d₀, δ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hMψ_det : (M.submatrix id ψ).det = minor B e := by
      let U : Matrix (Fin r) (Fin 2) ℤ := fun i b => (M.submatrix id ψ) (Sum.inl i) (Sum.inr b)
      have hblocks : M.submatrix id ψ =
          Matrix.fromBlocks (B.submatrix id e) U 0 (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
        ext (i | a) (i' | b)
        · change B i (ψ (Sum.inl i')) = B i (e i'); rw [hψ_l]
        · rfl
        · fin_cases a
          · change (if ψ (Sum.inl i') = j then 1 else 0) = 0; simp [hψ_l, hj i']
          · change (if ψ (Sum.inl i') = k then 1 else 0) = 0; simp [hψ_l, hk i']
        · fin_cases a <;> fin_cases b
          · change (if ψ (Sum.inr 0) = j then 1 else 0) = 1; simp [hψ_0]
          · change (if ψ (Sum.inr 1) = j then 1 else 0) = 0; simp [hψ_1, hjk.symm]
          · change (if ψ (Sum.inr 0) = k then 1 else 0) = 0; simp [hψ_0, hjk]
          · change (if ψ (Sum.inr 1) = k then 1 else 0) = 1; simp [hψ_1]
      rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]; rfl
    have hdet_eq : (M.submatrix id ψ).det * (N.submatrix ψ id).det = d₀ * δ j k := by
      rw [← Matrix.det_mul, ← hMN_eq, hMN_det]
    have habs := congrArg abs hdet_eq
    rw [abs_mul, abs_mul, hMψ_det, hN_abs ψ] at habs
    exact habs
  have hdetN_eq : |detN| = (x₀ : ℤ) * (y₀ : ℤ) := by
    have h0 := hprop e₀ he₀_inj p q hpq hp_not hq_not
    have hminor0 : minor B e₀ = d₀ := rfl
    rw [hminor0, hδ_pq] at h0
    have hxy_pos : (0 : ℤ) ≤ (x₀ : ℤ) * (y₀ : ℤ) := by positivity
    rw [abs_of_nonneg hxy_pos] at h0
    exact mul_left_cancel₀ (abs_ne_zero.mpr hd₀_ne) h0
  have hdetN_pos : 0 < |detN| := by
    rw [hdetN_eq]; exact mul_pos (by exact_mod_cast hx₀_pos) (by exact_mod_cast hy₀_pos)
  -- Saturation of ℤ-basis (u, w₂): |d₀| = t₀ * |detN| for some t₀ ≥ 1
  let X : ℕ := x₀ * y₀
  let Y : ℕ := d₀.natAbs
  have hX_pos : 0 < X := Nat.mul_pos hx₀_pos hy₀_pos
  have hY_pos : 0 < Y := Int.natAbs_pos.mpr hd₀_ne
  let g₀ : ℕ := Nat.gcd X Y
  have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left Y hX_pos
  let s₀ : ℕ := X / g₀
  let t₀ : ℕ := Y / g₀
  have hs₀_eq : g₀ * s₀ = X := Nat.mul_div_cancel' (Nat.gcd_dvd_left X Y)
  have ht₀_eq : g₀ * t₀ = Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right X Y)
  have hcop : Nat.Coprime s₀ t₀ := Nat.coprime_div_gcd_div_gcd hg₀_pos
  have hrel_nat : ∀ (e : Fin r → Fin (r + 2)) (he : Function.Injective e)
      (j k : Fin (r + 2)) (hjk : j ≠ k) (hj : ∀ i, e i ≠ j) (hk : ∀ i, e i ≠ k),
      (minor B e).natAbs * s₀ = t₀ * (δ j k).natAbs := by
    intro e he j k hjk hj hk
    have h := hprop e he j k hjk hj hk
    rw [hdetN_eq] at h
    have hnat : (minor B e).natAbs * X = Y * (δ j k).natAbs := by
      zify; simpa [X, Y, Int.natCast_natAbs] using h
    rw [← hs₀_eq, ← ht₀_eq] at hnat
    have : g₀ * ((minor B e).natAbs * s₀) = g₀ * (t₀ * (δ j k).natAbs) := by linarith
    exact Nat.eq_of_mul_eq_mul_left hg₀_pos this
  have hs1 : s₀ = 1 := by
    by_contra hs_ne
    obtain ⟨pr, hpr_prime, hpr_dvd⟩ := Nat.exists_prime_and_dvd hs_ne
    have hpr_dvd_δ : ∀ j k, (pr : ℤ) ∣ δ j k := by
      intro j k
      by_cases hjk : j = k
      · rw [hjk]; simp [δ]
      · obtain ⟨e, he, hj, hk⟩ := exists_inj_miss_two hjk
        have hrel := hrel_nat e he j k hjk hj hk
        have hsdvd : s₀ ∣ (δ j k).natAbs :=
          hcop.dvd_of_dvd_mul_left ⟨(minor B e).natAbs, by linarith⟩
        have hpdvd : pr ∣ (δ j k).natAbs := dvd_trans hpr_dvd hsdvd
        exact Int.natCast_dvd.mpr hpdvd
    have hex_j₀ : ∃ j₀, ¬ ((pr : ℤ) ∣ u j₀) := by
      by_contra hall; push Not at hall
      let u' : Fin (r + 2) → ℤ := fun j => u j / (pr : ℤ)
      have hu'_mul : ∀ j, (pr : ℤ) * u' j = u j := fun j => Int.mul_ediv_cancel' (hall j)
      have hu'_ker : ∀ i, ∑ j, B i j * u' j = 0 := by
        intro i
        have hpr_ne : (pr : ℤ) ≠ 0 := by exact_mod_cast hpr_prime.ne_zero
        apply mul_left_cancel₀ hpr_ne
        rw [mul_zero, Finset.mul_sum]
        have : ∑ j, (pr : ℤ) * (B i j * u' j) = ∑ j, B i j * u j := by
          apply Finset.sum_congr rfl; intro j _
          calc (pr : ℤ) * (B i j * u' j) = B i j * ((pr : ℤ) * u' j) := by ring
            _ = B i j * u j := by rw [hu'_mul j]
        rw [this, hu_ker i]
      obtain ⟨a, b, hab⟩ := huw_span u' hu'_ker
      have hzero : ∀ j, ((pr : ℤ) * a - 1) * u j + ((pr : ℤ) * b) * w₂ j = 0 := by
        intro j; have h1 := hu'_mul j; rw [hab j] at h1; linarith
      have ha := (huw_unique ((pr : ℤ) * a - 1) ((pr : ℤ) * b) hzero).1
      have hpr_dvd_1 : (pr : ℤ) ∣ 1 := ⟨a, by linarith⟩
      exact hpr_prime.not_dvd_one (Int.natCast_dvd_natCast.mp hpr_dvd_1)
    obtain ⟨j₀, hj₀_ndvd⟩ := hex_j₀
    let w : Fin (r + 2) → ℤ := fun k => (w₂ j₀ * u k - u j₀ * w₂ k) / (pr : ℤ)
    have hw_mul : ∀ k, (pr : ℤ) * w k = w₂ j₀ * u k - u j₀ * w₂ k := by
      intro k
      have hdvd : (pr : ℤ) ∣ w₂ j₀ * u k - u j₀ * w₂ k := by
        have : w₂ j₀ * u k - u j₀ * w₂ k = -δ j₀ k := by dsimp [δ]; ring
        rw [this]; exact dvd_neg.mpr (hpr_dvd_δ j₀ k)
      exact Int.mul_ediv_cancel' hdvd
    have hw_ker : ∀ i, ∑ k, B i k * w k = 0 := by
      intro i
      have hpr_ne : (pr : ℤ) ≠ 0 := by exact_mod_cast hpr_prime.ne_zero
      apply mul_left_cancel₀ hpr_ne
      rw [mul_zero, Finset.mul_sum]
      have : ∑ k, (pr : ℤ) * (B i k * w k) =
          w₂ j₀ * (∑ k, B i k * u k) - u j₀ * (∑ k, B i k * w₂ k) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _
        calc (pr : ℤ) * (B i k * w k) = B i k * ((pr : ℤ) * w k) := by ring
          _ = B i k * (w₂ j₀ * u k - u j₀ * w₂ k) := by rw [hw_mul k]
          _ = w₂ j₀ * (B i k * u k) - u j₀ * (B i k * w₂ k) := by ring
      rw [this, hu_ker i, hw₂_ker i, mul_zero, mul_zero, sub_zero]
    obtain ⟨a, b, hab⟩ := huw_span w hw_ker
    have hzero : ∀ k, ((pr : ℤ) * a - w₂ j₀) * u k + ((pr : ℤ) * b + u j₀) * w₂ k = 0 := by
      intro k; have h1 := hw_mul k; rw [hab k] at h1; linarith
    have hb0 := (huw_unique ((pr : ℤ) * a - w₂ j₀) ((pr : ℤ) * b + u j₀) hzero).2
    exact hj₀_ndvd ⟨-b, by linarith⟩
  have ht₀_pos : 1 ≤ t₀ := by
    rcases Nat.eq_zero_or_pos t₀ with ht0 | hpos
    · rw [ht0, mul_zero] at ht₀_eq; exact absurd ht₀_eq.symm hY_pos.ne'
    · exact hpos
  have hd₀_eq : |d₀| = (t₀ : ℤ) * |detN| := by
    have hY_eq : Y = X * t₀ := by rw [← ht₀_eq, ← hs₀_eq, hs1, mul_one]
    have h1 : (Y : ℤ) = (t₀ : ℤ) * (X : ℤ) := by
      have : (Y : ℤ) = (X : ℤ) * (t₀ : ℤ) := by exact_mod_cast hY_eq
      linarith
    rw [hdetN_eq]
    simpa [X, Y, Int.natCast_natAbs] using h1
  have hGtD : g * t₀ ≤ D := by
    have h1 : (t₀ : ℤ) ≤ |d₀| := by
      rw [hd₀_eq]
      have : (1 : ℤ) ≤ |detN| := by omega
      nlinarith
    have h2 : (g : ℤ) * (t₀ : ℤ) ≤ (D : ℤ) := by
      calc (g : ℤ) * (t₀ : ℤ) ≤ (g : ℤ) * |d₀| :=
            mul_le_mul_of_nonneg_left h1 (by omega)
        _ = (g : ℤ) * |minor B e₀| := rfl
        _ ≤ (D : ℤ) := hB_bd e₀
    exact_mod_cast h2
  have hδ_bd : ∀ j k, ((g * t₀ : ℕ) : ℤ) * |δ j k| ≤ D := by
    intro j k
    by_cases hjk : j = k
    · rw [hjk]; simp [δ]
    · obtain ⟨e, he, hj, hk⟩ := exists_inj_miss_two hjk
      have h := hprop e he j k hjk hj hk
      rw [hd₀_eq] at h
      have heq : |minor B e| = (t₀ : ℤ) * |δ j k| := by
        have h1 : |minor B e| * |detN| = ((t₀ : ℤ) * |δ j k|) * |detN| := by linarith
        exact mul_right_cancel₀ hdetN_pos.ne' h1
      have hbd := hB_bd e
      rw [heq] at hbd
      have : ((g * t₀ : ℕ) : ℤ) * |δ j k| = (g : ℤ) * ((t₀ : ℤ) * |δ j k|) := by push_cast; ring
      rw [this]; exact hbd
  -- Target objective vector bc = (c·u, c·w₂) and its 2x2 determinant bound via M_c * N
  let b : Fin (r + 2) → ℤ × ℤ := fun j => (u j, w₂ j)
  let bc : ℤ × ℤ := (∑ j, c j * u j, ∑ j, c j * w₂ j)
  let A_c : Matrix (Fin (r + 1)) (Fin (r + 2)) ℤ := Matrix.of (Fin.cons c (fun i => B i))
  have hdetc : ∀ j, (t₀ : ℤ) * |det2 bc (b j)| ≤ D := by
    intro j
    obtain ⟨ψ_j0, hψj0_l, hψj0_r⟩ := equiv_miss_one j
    let e_idx := reindexRows r
    let ψ_j : Fin r ⊕ Fin 2 ≃ Fin (r + 2) := e_idx.symm.trans ψ_j0
    let M_c : Matrix (Fin r ⊕ Fin 2) (Fin (r + 2)) ℤ := fun row col =>
      match row with
      | Sum.inl i => B i col
      | Sum.inr 0 => c col
      | Sum.inr 1 => if col = j then 1 else 0
    have hMN_eq : M_c * N = (M_c.submatrix id ψ_j) * (N.submatrix ψ_j id) := by
      ext row col
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      exact (Equiv.sum_comp ψ_j (fun t => M_c row t * N t col)).symm
    have hMN_det : (M_c * N).det = d₀ * det2 bc (b j) := by
      let C : Matrix (Fin 2) (Fin r) ℤ := fun a i => (M_c * N) (Sum.inr a) (Sum.inl i)
      let D2 : Matrix (Fin 2) (Fin 2) ℤ := !![bc.1, bc.2; u j, w₂ j]
      have hblocks : M_c * N = Matrix.fromBlocks B₀ 0 C D2 := by
        ext (i | a) (i' | k)
        · change ∑ col, B i col * (if col = e₀ i' then 1 else 0) = B i (e₀ i'); simp
        · fin_cases k
          · change ∑ col, B i col * u col = 0; exact hu_ker i
          · change ∑ col, B i col * w₂ col = 0; exact hw₂_ker i
        · rfl
        · fin_cases a <;> fin_cases k
          · change ∑ col, c col * u col = bc.1; rfl
          · change ∑ col, c col * w₂ col = bc.2; rfl
          · change ∑ col, (if col = j then 1 else 0) * u col = u j; simp
          · change ∑ col, (if col = j then 1 else 0) * w₂ col = w₂ j; simp
      rw [hblocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two]
      simp only [D2, d₀, det2, b, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hMψ_det : (M_c.submatrix id ψ_j).det = minor A_c j.succAbove := by
      rw [← Matrix.det_reindex_self e_idx.symm (M_c.submatrix id ψ_j)]
      let U : Matrix (Fin (r + 1)) (Fin 1) ℤ :=
        fun k a => ((M_c.submatrix id ψ_j).submatrix e_idx e_idx) (Sum.inl k) (Sum.inr a)
      have hblocks : (M_c.submatrix id ψ_j).submatrix e_idx e_idx =
          Matrix.fromBlocks (A_c.submatrix id j.succAbove) U 0 (1 : Matrix (Fin 1) (Fin 1) ℤ) := by
        ext (k | a) (l | b')
        · change M_c (e_idx (Sum.inl k)) (ψ_j (e_idx (Sum.inl l))) = A_c k (j.succAbove l)
          have hcol : ψ_j (e_idx (Sum.inl l)) = j.succAbove l := by
            dsimp [ψ_j]; rw [Equiv.symm_apply_apply, hψj0_l]
          rw [hcol]
          refine Fin.cases ?_ (fun i => ?_) k
          · rfl
          · rfl
        · rfl
        · fin_cases a
          change (if ψ_j (e_idx (Sum.inl l)) = j then 1 else 0) = 0
          have hcol : ψ_j (e_idx (Sum.inl l)) = j.succAbove l := by
            dsimp [ψ_j]; rw [Equiv.symm_apply_apply, hψj0_l]
          rw [hcol, if_neg (Fin.succAbove_ne j l)]
        · fin_cases a; fin_cases b'
          change (if ψ_j (e_idx (Sum.inr 0)) = j then 1 else 0) = 1
          have hcol : ψ_j (e_idx (Sum.inr 0)) = j := by
            dsimp [ψ_j]; rw [Equiv.symm_apply_apply, hψj0_r]
          rw [hcol, if_pos rfl]
      change ((M_c.submatrix id ψ_j).submatrix e_idx e_idx).det = minor A_c j.succAbove
      rw [hblocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]; rfl
    have hdet_eq : (M_c.submatrix id ψ_j).det * (N.submatrix ψ_j id).det = d₀ * det2 bc (b j) := by
      rw [← Matrix.det_mul, ← hMN_eq, hMN_det]
    have habs := congrArg abs hdet_eq
    rw [abs_mul, abs_mul, hMψ_det, hN_abs ψ_j, hd₀_eq] at habs
    have heq : |minor A_c j.succAbove| = (t₀ : ℤ) * |det2 bc (b j)| := by
      have h1 : |minor A_c j.succAbove| * |detN| = ((t₀ : ℤ) * |det2 bc (b j)|) * |detN| := by
        linarith
      exact mul_right_cancel₀ hdetN_pos.ne' h1
    rw [← heq]; exact hc_bd j.succAbove
  -- Express v = p₁ • u + p₂ • w₂ in ℝ² and apply proximity_2d_obj
  let p₂ : ℝ := v q / (y₀ : ℝ)
  let p₁ : ℝ := (v p - p₂ * (w₂ p : ℝ)) / (x₀ : ℝ)
  have hv_eq : ∀ j, v j = (u j : ℝ) * p₁ + (w₂ j : ℝ) * p₂ := by
    let d : Fin (r + 2) → ℝ := fun j => v j - ((u j : ℝ) * p₁ + (w₂ j : ℝ) * p₂)
    have hx₀_r : (x₀ : ℝ) ≠ 0 := by exact_mod_cast hx₀_pos.ne'
    have hy₀_r : (y₀ : ℝ) ≠ 0 := by exact_mod_cast hy₀_pos.ne'
    have hdp : d p = 0 := by
      dsimp [d, p₁]; rw [hup, show (Nat.find hex_x₀ : ℤ) = (x₀ : ℤ) from rfl]
      push_cast; field_simp [hx₀_r]; ring
    have hdq : d q = 0 := by
      dsimp [d, p₂]; rw [huq, hw₂q, show (Nat.find hex_y₀ : ℤ) = (y₀ : ℤ) from rfl]
      push_cast; field_simp [hy₀_r]; ring
    have hd_ker : ∀ i, ∑ j, (B i j : ℝ) * d j = 0 := by
      intro i
      have hu_r : ∑ j, (B i j : ℝ) * (u j : ℝ) = 0 := by exact_mod_cast hu_ker i
      have hw_r : ∑ j, (B i j : ℝ) * (w₂ j : ℝ) = 0 := by exact_mod_cast hw₂_ker i
      calc ∑ j, (B i j : ℝ) * (v j - ((u j : ℝ) * p₁ + (w₂ j : ℝ) * p₂))
          = (∑ j, (B i j : ℝ) * v j) - p₁ * (∑ j, (B i j : ℝ) * (u j : ℝ)) -
              p₂ * (∑ j, (B i j : ℝ) * (w₂ j : ℝ)) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro j _; ring
        _ = 0 := by rw [hv i, hu_r, hw_r, mul_zero, mul_zero, sub_zero, sub_zero]
    have hd0 := hker_zero_ℝ d hd_ker hdp hdq
    intro j
    have := congrFun hd0 j; dsimp [d] at this; linarith
  have hobj_eq : (∑ j, (c j : ℝ) * v j) = rdot bc (p₁, p₂) := by
    dsimp [rdot, bc]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hv_eq j]; ring
  rw [hobj_eq]
  exact proximity_2d_obj hg ht₀_pos hGtD b bc
    (fun j k => by
      dsimp [b, det2]
      rw [show u j * w₂ k - w₂ j * u k = δ j k by dsimp [δ]; ring]
      exact hδ_bd j k)
    hdetc
    ⟨p, q, by
      dsimp [b, det2]
      rw [show u p * w₂ q - w₂ p * u q = δ p q by dsimp [δ]; ring, hδ_pq]
      positivity⟩
    (p₁, p₂)
    (fun j => by dsimp [rdot, b]; rw [← hv_eq j]; exact hv_nn j)
    (fun w hw => by
      let z : Fin (r + 2) → ℤ := fun j => w.1 * u j + w.2 * w₂ j
      have hz_ker : ∀ i, ∑ j, B i j * z j = 0 := by
        intro i
        calc ∑ j, B i j * (w.1 * u j + w.2 * w₂ j)
            = w.1 * (∑ j, B i j * u j) + w.2 * (∑ j, B i j * w₂ j) := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl; intro j _; ring
          _ = 0 := by rw [hu_ker i, hw₂_ker i, mul_zero, mul_zero, add_zero]
      have hz_box : ∀ j, 0 ≤ z j ∧ (z j : ℝ) < v j + 1 := by
        intro j
        have hwj := hw j
        have hz_eq : z j = idot (b j) w := by dsimp [z, idot, b]; ring
        have hv_j : v j = rdot (b j) (p₁, p₂) := by dsimp [rdot, b]; exact hv_eq j
        rw [hz_eq, hv_j]; exact hwj
      have hz0 := hiso z hz_ker hz_box
      have huniq := huw_unique w.1 w.2 (fun j => congrFun hz0 j)
      exact Prod.ext huniq.1 huniq.2)

theorem main : OMA.R_g_ip_proximity_delta_minus_1_R2_H3_R1.H2 := by
  intro r s g D B c hg _hgD hB_nz hB_bd hc_bd v hv _hi hiso _hr2 hs
  subst hs
  obtain ⟨B', c', v', hB'_nz, hB'_bd, hc'_bd, hv'_nn, hcv_eq, hv', hiso'⟩ :=
    reduce_nonneg_obj B c hB_nz hB_bd hc_bd v hv hiso
  rw [← hcv_eq]
  exact case_planar_obj hg B' c' hB'_nz hB'_bd hc'_bd v' hv'_nn hv' hiso'

end OMA.IPProximityR2H3R1H2

theorem OMA.solution : OMA.R_g_ip_proximity_delta_minus_1_R2_H3_R1.H2 :=
  OMA.IPProximityR2H3R1H2.main
