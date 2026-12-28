import OMAReductions.R_ElliottHalberstamConjecture_elliott_halberstam_R1
import Mathlib

/-!
# Bombieri-Vinogradov (`q ≤ √x`) vs. Beyond-1/2 Splitting for the Elliott-Halberstam Conjecture

Refines `ElliottHalberstamConjecture.elliott_halberstam.R1.H2` by proving unconditionally:
1. For `k = 0`, the exponent is `1 - 1 / 2 = 1 / 2` and `⌊(x : ℝ) ^ (1 / 2 : ℝ)⌋₊ = Nat.sqrt x`,
   isolating the classical Bombieri-Vinogradov theorem (`H1`).
2. For every `k ≥ 1` and `x ≥ 1`, `Nat.sqrt x ≤ ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊`, so the
   modulus sum splits cleanly into the Bombieri-Vinogradov range `Icc 1 (Nat.sqrt x)` and the
   beyond-1/2 range `Ioc (Nat.sqrt x) ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊`.
3. For `x ≥ 8`, `2 ≤ Real.log (x : ℝ)`, so applying `H1` at log-power `m + 1` bounds the
   Bombieri-Vinogradov prefix by `(1 / 2) * (x / (log x) ^ m)`, leaving only the strictly
   beyond-1/2 range (`H2`).
-/

open ElliottHalberstamConjecture

namespace OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1_H2_R1

private lemma floor_rpow_half_eq_nat_sqrt (x : ℕ) :
    ⌊(x : ℝ) ^ (1 - 1 / ((0 : ℕ) + 2 : ℝ))⌋₊ = Nat.sqrt x := by
  have hexp : (1 - 1 / ((0 : ℕ) + 2 : ℝ)) = (1 / 2 : ℝ) := by norm_num
  rw [hexp, ← Real.sqrt_eq_rpow]
  refine Nat.floor_eq_iff (Real.sqrt_nonneg _) |>.mpr ⟨?_, ?_⟩
  · rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
    exact_mod_cast Nat.sqrt_le x
  · rw [Real.sqrt_lt' (by positivity)]
    have hlt : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
    have hlt' : (x : ℝ) < ((Nat.sqrt x : ℝ) + 1) ^ 2 := by
      rw [sq]
      exact_mod_cast hlt
    exact hlt'

private lemma nat_sqrt_le_floor_rpow {k x : ℕ} (hx : 1 ≤ x) :
    Nat.sqrt x ≤ ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊ := by
  rw [← floor_rpow_half_eq_nat_sqrt x]
  apply Nat.floor_mono
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  apply Real.rpow_le_rpow_of_exponent_le hx1
  have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hinv : 1 / ((k : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
  norm_num
  rw [one_div] at hinv
  linarith

private lemma two_le_log_of_ge_eight {x : ℕ} (hx : 8 ≤ x) :
    (2 : ℝ) ≤ Real.log (x : ℝ) := by
  have hexp : Real.exp 2 ≤ (x : ℝ) := by
    have he : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have h8 : (8 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    nlinarith [Real.exp_pos 1]
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact hexp

private lemma Icc_split_at_sqrt {a b : ℕ} (hab : a ≤ b) :
    Finset.Icc 1 b = Finset.Icc 1 a ∪ Finset.Ioc a b := by
  ext q
  simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
  omega

private lemma Icc_disjoint_Ioc (a b : ℕ) :
    Disjoint (Finset.Icc 1 a) (Finset.Ioc a b) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
  omega

/-- Classical Bombieri-Vinogradov level-1/2 range `1 ≤ q ≤ Nat.sqrt x`. -/
def H1 : Prop :=
  ∀ m : ℕ, ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
    ∑ q ∈ Finset.Icc 1 (Nat.sqrt x), E x q ≤ (x : ℝ) / Real.log (x : ℝ) ^ m

/-- Strictly beyond-1/2 Elliott-Halberstam range `Nat.sqrt x < q ≤ ⌊x ^ (1 - 1 / (k + 2))⌋₊`
for `1 ≤ k`, with half the error budget. -/
def H2 : Prop :=
  ∀ k m : ℕ, 1 ≤ k → ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
    ∑ q ∈ Finset.Ioc (Nat.sqrt x) ⌊(x : ℝ) ^ (1 - 1 / ((k : ℝ) + 2))⌋₊, E x q ≤
      (1 / 2 : ℝ) * ((x : ℝ) / Real.log (x : ℝ) ^ m)

theorem main : H1 → H2 → OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1.H2 := by
  intro h1 h2 k m
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · obtain ⟨X₀, hX₀⟩ := h1 m
    refine ⟨X₀, fun x hx => ?_⟩
    have hfl : ⌊(x : ℝ) ^ (1 - 1 / (((0 : ℕ) : ℝ) + 2))⌋₊ = Nat.sqrt x :=
      floor_rpow_half_eq_nat_sqrt x
    rw [hfl]
    exact hX₀ x hx
  · obtain ⟨X₁, hX₁⟩ := h1 (m + 1)
    obtain ⟨X₂, hX₂⟩ := h2 k m hkpos
    refine ⟨max (max X₁ X₂) 8, fun x hx => ?_⟩
    have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left X₁ X₂) (le_max_left _ _)) hx
    have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right X₁ X₂) (le_max_left _ _)) hx
    have hx8 : 8 ≤ x := le_trans (le_max_right _ _) hx
    have hsq_le := nat_sqrt_le_floor_rpow (k := k) (x := x) (by omega)
    rw [Icc_split_at_sqrt hsq_le, Finset.sum_union (Icc_disjoint_Ioc _ _)]
    have hlog2 : (2 : ℝ) ≤ Real.log (x : ℝ) := two_le_log_of_ge_eight hx8
    have hlog_pos : (0 : ℝ) < Real.log (x : ℝ) := by linarith
    have hbv : ∑ q ∈ Finset.Icc 1 (Nat.sqrt x), E x q ≤
        (1 / 2 : ℝ) * ((x : ℝ) / Real.log (x : ℝ) ^ m) := by
      calc
        ∑ q ∈ Finset.Icc 1 (Nat.sqrt x), E x q
            ≤ (x : ℝ) / Real.log (x : ℝ) ^ (m + 1) := hX₁ x hx1
        _ = (1 / Real.log (x : ℝ)) * ((x : ℝ) / Real.log (x : ℝ) ^ m) := by
              rw [pow_succ]
              field_simp [hlog_pos.ne']
        _ ≤ (1 / 2 : ℝ) * ((x : ℝ) / Real.log (x : ℝ) ^ m) := by
              have hinv : 1 / Real.log (x : ℝ) ≤ 1 / 2 :=
                one_div_le_one_div_of_le (by norm_num) hlog2
              have hnn : (0 : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) ^ m := by positivity
              exact mul_le_mul_of_nonneg_right hinv hnn
    have htail := hX₂ x hx2
    linarith

end OMA.R_ElliottHalberstamConjecture_elliott_halberstam_R1_H2_R1
