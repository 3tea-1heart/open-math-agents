import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealBatch8_16

private def P1 (M b : ℤ) : ℤ := M ^ 3 - 7 * M ^ 2 * b + 14 * M * b ^ 2 - 7 * b ^ 3

private lemma P1_le_cube {M b : ℤ} (hb : 0 ≤ b) : P1 M b ≤ M ^ 3 := by
  have h : M ^ 3 - P1 M b = 7 * b * (M - b) ^ 2 := by unfold P1; ring
  nlinarith [sq_nonneg (M - b)]

private lemma P1_dec3 {M x y : ℤ} (hM : 0 ≤ M) (hxy : x ≤ y) (hx : M ≤ x) :
    P1 M y ≤ P1 M x := by
  have hQ : 0 ≤ y ^ 2 + x * y + x ^ 2 - 2 * M * (x + y) + M ^ 2 := by
    have hid : y ^ 2 + x * y + x ^ 2 - 2 * M * (x + y) + M ^ 2 =
        (x - M) ^ 2 + (x - M) * (y - M) + (y - M) ^ 2 + M * (x - M) + M * (y - M) := by ring
    rw [hid]
    nlinarith
  have hdiff : P1 M x - P1 M y = 7 * (y - x) * (y ^ 2 + x * y + x ^ 2 - 2 * M * (x + y) + M ^ 2) := by
    unfold P1; ring
  nlinarith

end BealBatch8_16

open BealBatch8_16

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro a b t ha u v c d _ hb7 _ _ _ _ _ _ _ huv _ hc0 hd127 hacd h2uv _ _ hd126 _ _ _ _ heq
  have h4b : 3 * v ^ 2 = 4 * (b : ℤ) - c ^ 14 := by
    calc 3 * v ^ 2 = 4 * (u ^ 2 - u * v + v ^ 2) - (2 * u - v) ^ 2 := by ring
      _ = 4 * (b : ℤ) - (c ^ 7) ^ 2 := by rw [huv, h2uv]
      _ = 4 * (b : ℤ) - c ^ 14 := by ring
  have hP : P1 (c ^ 14) (b : ℤ) = d ^ 7 := by
    calc P1 (c ^ 14) (b : ℤ)
        = (b : ℤ) ^ 3 - 6 * (b : ℤ) ^ 2 * (4 * (b : ℤ) - c ^ 14) +
          5 * (b : ℤ) * (4 * (b : ℤ) - c ^ 14) ^ 2 - (4 * (b : ℤ) - c ^ 14) ^ 3 := by
            unfold P1; ring
      _ = (b : ℤ) ^ 3 - 6 * (b : ℤ) ^ 2 * (3 * v ^ 2) +
          5 * (b : ℤ) * (3 * v ^ 2) ^ 2 - (3 * v ^ 2) ^ 3 := by rw [← h4b]
      _ = (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 := by ring
      _ = d ^ 7 := heq
  have habs : a = c.natAbs * d.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hacd
  have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
  have hd_le : d.natAbs ≤ 300 := by
    have : 1 * d.natAbs ≤ c.natAbs * d.natAbs := Nat.mul_le_mul_right d.natAbs hc1
    omega
  have hcases : (c = -1 ∧ d = -251) ∨ (c = 1 ∧ d = 127) ∨ (c = 2 ∧ d = 127) ∨ (c = 1 ∧ d = 253) := by
    have hd_cases : d = -251 ∨ d = 127 ∨ d = 253 := by omega
    rcases hd_cases with rfl | rfl | rfl
    · have : c.natAbs ≤ 1 := by omega
      have : c = -1 := by omega
      exact Or.inl ⟨this, rfl⟩
    · have : c.natAbs ≤ 2 := by omega
      have : c = 1 ∨ c = 2 := by omega
      rcases this with rfl | rfl
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · have : c.natAbs ≤ 1 := by omega
      have : c = 1 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨this, rfl⟩))
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hP1 : P1 1 (b : ℤ) = (-251 : ℤ) ^ 7 := by simpa using hP
    by_cases hle : (b : ℤ) ≤ 207749
    · have h1 : P1 1 207749 ≤ P1 1 (b : ℤ) := P1_dec3 (by decide) hle (by omega)
      have h2 : (-251 : ℤ) ^ 7 < P1 1 207749 := by decide +kernel
      omega
    · have h1 : P1 1 (b : ℤ) ≤ P1 1 207750 := P1_dec3 (by decide) (by omega) (by decide)
      have h2 : P1 1 207750 < (-251 : ℤ) ^ 7 := by decide +kernel
      omega
  · have := P1_le_cube (M := (1 : ℤ) ^ 14) (b := (b : ℤ)) (by omega)
    have : ((1 : ℤ) ^ 14) ^ 3 < (127 : ℤ) ^ 7 := by decide +kernel
    omega
  · have := P1_le_cube (M := (2 : ℤ) ^ 14) (b := (b : ℤ)) (by omega)
    have : ((2 : ℤ) ^ 14) ^ 3 < (127 : ℤ) ^ 7 := by decide +kernel
    omega
  · have := P1_le_cube (M := (1 : ℤ) ^ 14) (b := (b : ℤ)) (by omega)
    have : ((1 : ℤ) ^ 14) ^ 3 < (253 : ℤ) ^ 7 := by decide +kernel
    omega
