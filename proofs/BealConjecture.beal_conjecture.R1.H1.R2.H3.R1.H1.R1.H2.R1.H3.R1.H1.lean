import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace BealBatch8_17

private def P1 (M b : ℤ) : ℤ := M ^ 3 - 7 * M ^ 2 * b + 14 * M * b ^ 2 - 7 * b ^ 3

private lemma P1_dec1 {M x y : ℤ} (hM : 0 ≤ M) (hxy : x ≤ y) (hy : 3 * y ≤ M) :
    P1 M y ≤ P1 M x := by
  have hQ : 0 ≤ 3 * (y ^ 2 + x * y + x ^ 2 - 2 * M * (x + y) + M ^ 2) := by
    have hid : 3 * (y ^ 2 + x * y + x ^ 2 - 2 * M * (x + y) + M ^ 2) =
        (M - 3 * x) * (M - 3 * y) + M * (2 * M - 3 * x - 3 * y) + 3 * (x - y) ^ 2 := by ring
    rw [hid]
    nlinarith
  have hdiff : P1 M x - P1 M y = 7 * (y - x) * (y ^ 2 + x * y + x ^ 2 - 2 * M * (x + y) + M ^ 2) := by
    unfold P1; ring
  nlinarith

private lemma P1_inc2 {M x y : ℤ} (hxy : x ≤ y) (hx : M ≤ 3 * x) (hy : y ≤ M) :
    P1 M x ≤ P1 M y := by
  have hQ : 0 ≤ 6 * (2 * M * (x + y) - M ^ 2 - y ^ 2 - x * y - x ^ 2) := by
    have hid : 6 * (2 * M * (x + y) - M ^ 2 - y ^ 2 - x * y - x ^ 2) =
        2 * (M - x) * (3 * x - M) + 2 * (M - y) * (3 * y - M) +
        (M - x) * (3 * y - M) + (M - y) * (3 * x - M) := by ring
    rw [hid]
    nlinarith
  have hdiff : P1 M y - P1 M x = 7 * (y - x) * (2 * M * (x + y) - M ^ 2 - y ^ 2 - x * y - x ^ 2) := by
    unfold P1; ring
  nlinarith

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

private lemma P1_ne_of_brackets {M R b b1 b2 b3 : ℤ} (hM : 0 ≤ M)
    (h1_hi : 3 * b1 ≤ M) (h1_lo : P1 M (b1 + 1) < R) (h1_gt : R < P1 M b1)
    (h2_lo : M ≤ 3 * b2) (h2_hi : b2 + 1 ≤ M) (h2_lt : P1 M b2 < R) (h2_gt : R < P1 M (b2 + 1))
    (h3_lo : M ≤ b3) (h3_gt : R < P1 M b3) (h3_lt : P1 M (b3 + 1) < R)
    (heq : P1 M b = R) : False := by
  by_cases hc1 : 3 * b ≤ M
  · by_cases hle : b ≤ b1
    · have := P1_dec1 hM hle h1_hi; omega
    · have := P1_dec1 hM (show b1 + 1 ≤ b by omega) hc1; omega
  · by_cases hc2 : b ≤ M
    · by_cases hle : b ≤ b2
      · have := P1_inc2 (M := M) hle (by omega) (by omega); omega
      · have := P1_inc2 (M := M) (show b2 + 1 ≤ b by omega) (by omega) hc2; omega
    · by_cases hle : b ≤ b3
      · have := P1_dec3 hM hle (by omega); omega
      · have := P1_dec3 hM (show b3 + 1 ≤ b by omega) (by omega); omega

private theorem brackets_ok :
    let M : ℤ := 117649 ^ 2
    let R : ℤ := 7 * (-41) ^ 7
    3 * (3640587553 : ℤ) ≤ M ∧ P1 M (3640587553 + 1) < R ∧ R < P1 M 3640587553 ∧
    M ≤ 3 * (5660961222 : ℤ) ∧ (5660961222 : ℤ) + 1 ≤ M ∧ P1 M 5660961222 < R ∧ R < P1 M (5660961222 + 1) ∧
    M ≤ (18381025626 : ℤ) ∧ R < P1 M 18381025626 ∧ P1 M (18381025626 + 1) < R := by
  decide +kernel

end BealBatch8_17

open BealBatch8_17

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R2_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro a b t ha u v c d _ _ _ _ _ _ _ _ _ huv _ hc0 hd41 hacd h2uv _ hd126 _ _ _ _ _ heq
  have habs : a = 7 * c.natAbs * d.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hacd
  have hc1 : 1 ≤ c.natAbs := Int.natAbs_pos.mpr hc0
  have hd_le : d.natAbs ≤ 42 := by
    by_contra hgt
    have : 7 * 1 * 43 ≤ 7 * c.natAbs * d.natAbs :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 7 hc1) (by omega)
    omega
  have hd_val : d = -41 := by omega
  have hc_val : c = -1 := by
    subst hd_val
    have : (a : ℤ) = -287 * c := by linarith
    omega
  subst hd_val; subst hc_val
  have h4b : 3 * v ^ 2 = 4 * (b : ℤ) - 117649 ^ 2 := by
    calc 3 * v ^ 2 = 4 * (u ^ 2 - u * v + v ^ 2) - (2 * u - v) ^ 2 := by ring
      _ = 4 * (b : ℤ) - (117649 * (-1 : ℤ) ^ 7) ^ 2 := by rw [huv, h2uv]
      _ = 4 * (b : ℤ) - 117649 ^ 2 := by ring
  have hP : P1 (117649 ^ 2) (b : ℤ) = 7 * (-41) ^ 7 := by
    calc P1 (117649 ^ 2) (b : ℤ)
        = (b : ℤ) ^ 3 - 6 * (b : ℤ) ^ 2 * (4 * (b : ℤ) - 117649 ^ 2) +
          5 * (b : ℤ) * (4 * (b : ℤ) - 117649 ^ 2) ^ 2 - (4 * (b : ℤ) - 117649 ^ 2) ^ 3 := by
            unfold P1; ring
      _ = (b : ℤ) ^ 3 - 6 * (b : ℤ) ^ 2 * (3 * v ^ 2) +
          5 * (b : ℤ) * (3 * v ^ 2) ^ 2 - (3 * v ^ 2) ^ 3 := by rw [← h4b]
      _ = (b : ℤ) ^ 3 - 18 * (b : ℤ) ^ 2 * v ^ 2 + 45 * (b : ℤ) * v ^ 4 - 27 * v ^ 6 := by ring
      _ = 7 * (-41) ^ 7 := heq
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := brackets_ok
  exact P1_ne_of_brackets (by decide) h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hP
