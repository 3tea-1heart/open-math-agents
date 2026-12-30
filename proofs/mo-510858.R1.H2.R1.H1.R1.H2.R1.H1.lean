import OMAReductions.R_mo_510858_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_510858_R1_H2_R1_H1_R1_H2_R1_H1

open SimpleGraph
open OMA.R_mo_510858_R1_H2_R1_H1_R1_H2_R1

private abbrev distBall {V : Type} (G : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {x | G.dist v x ≤ r}

private def QuarticSmall {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ r : ℕ, 1 ≤ r ∧
    ((distBall G v r).ncard : ℝ) < c * (r : ℝ) ^ 4

private def SmallVolumeDoublingScales {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ (N : ℕ) (c : ℝ), 0 < c → ∃ r : ℕ, N ≤ r ∧
    ((distBall G v r).ncard : ℝ) < c * (r : ℝ) ^ 4 ∧
    (distBall G v (3 * r)).ncard ≤ 625 * (distBall G v r).ncard

private theorem doubles {V : Type} {G : SimpleGraph V} [G.LocallyFinite]
    (hc : G.Connected) (v : V) (hs : QuarticSmall G v) : SmallVolumeDoublingScales G v := by
  classical
  intro N ε hε
  by_contra! h
  let M := max 1 N
  let c : ℝ := min ((3 * (M : ℝ)) ^ 4)⁻¹ (ε / 625)
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast le_max_left 1 N
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  have hc₁ : c ≤ ((3 * (M : ℝ)) ^ 4)⁻¹ := min_le_left _ _
  have hc₂ : 625 * c ≤ ε := by
    have hbound : c ≤ ε / 625 := min_le_right _ _
    linarith
  have hgrow (r : ℕ) : c * (r : ℝ) ^ 4 ≤ (distBall G v r).ncard := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases hr : r < 3 * M
      · have hr' : (r : ℝ) ≤ 3 * (M : ℝ) := by exact_mod_cast hr.le
        have hpow := pow_le_pow_left₀ (Nat.cast_nonneg r : (0 : ℝ) ≤ r) hr' 4
        have hcalc : c * (r : ℝ) ^ 4 ≤ 1 := by
          calc
            c * (r : ℝ) ^ 4 ≤ ((3 * (M : ℝ)) ^ 4)⁻¹ * (r : ℝ) ^ 4 :=
              mul_le_mul_of_nonneg_right hc₁ (by positivity)
            _ ≤ 1 := by
              rw [inv_mul_eq_div]
              exact (div_le_one (by positivity)).mpr hpow
        exact hcalc.trans (by exact_mod_cast one_le_ballCard hc v r)
      · let s := r / 3
        have hsM : M ≤ s := by omega
        have hsN : N ≤ s := (le_max_right 1 N).trans hsM
        have hspos : 1 ≤ s := (le_max_left 1 N).trans hsM
        have hslt : s < r := by omega
        have h3sr : 3 * s ≤ r := by omega
        have hrs : r ≤ 5 * s := by omega
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg r : (0 : ℝ) ≤ r)
          (show (r : ℝ) ≤ 5 * (s : ℝ) by exact_mod_cast hrs) 4
        have hsub : distBall G v (3 * s) ⊆ distBall G v r := fun x hx => le_trans hx h3sr
        have hcard := Set.ncard_le_ncard hsub (finiteBall hc v r)
        have h625 : 625 * (c * (s : ℝ) ^ 4) ≤ ((distBall G v r).ncard : ℝ) := by
          by_cases hsmall : ((distBall G v s).ncard : ℝ) < ε * (s : ℝ) ^ 4
          · have hstep : (625 : ℝ) * ((distBall G v s).ncard : ℝ) ≤
                ((distBall G v r).ncard : ℝ) := by
              exact_mod_cast (h s hsN hsmall).le.trans hcard
            exact (mul_le_mul_of_nonneg_left (ih s hslt) (by norm_num)).trans hstep
          · have hmono := Set.ncard_le_ncard
              (show distBall G v s ⊆ distBall G v r from fun _ hx =>
                hx.trans (by omega : s ≤ r)) (finiteBall hc v r)
            calc
              625 * (c * (s : ℝ) ^ 4) = (625 * c) * (s : ℝ) ^ 4 := by ring
              _ ≤ ε * (s : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hc₂ (by positivity)
              _ ≤ (distBall G v s).ncard := le_of_not_gt hsmall
              _ ≤ _ := by exact_mod_cast hmono
        calc
          c * (r : ℝ) ^ 4 ≤ c * (5 * (s : ℝ)) ^ 4 :=
            mul_le_mul_of_nonneg_left hp hcpos.le
          _ = 625 * (c * (s : ℝ) ^ 4) := by ring
          _ ≤ _ := h625
  obtain ⟨r, _, hr⟩ := hs c hcpos
  exact (not_lt_of_ge (hgrow r)) hr

end OMA.P_mo_510858_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_510858_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V G _ v
  dsimp only
  intro hc hs
  exact OMA.P_mo_510858_R1_H2_R1_H1_R1_H2_R1_H1.doubles hc v hs
