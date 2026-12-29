import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1

-- Credit: @derek1403, @justinehler
-- Clean 4-way affine-invariant geometric partition of two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H1
-- (|supp psi| = 14, maxLine <= 4, full difference cover, no two empty parallel lines; 92 affine orbits total)
-- according to max parallel 4-line count, number of directions with >= 2 parallel 4-lines,
-- and presence of an empty affine line:
--   H1: exists a direction with >= 3 parallel 4-lines (23 affine orbits);
--   H2: max parallel 4-lines <= 2, and <= 2 directions have >= 2 parallel 4-lines (21 orbits);
--   H3: max parallel 4-lines <= 2, >= 3 directions have >= 2 parallel 4-lines, and exists an empty line (18 orbits);
--   H4: max parallel 4-lines <= 2, >= 3 directions have >= 2 parallel 4-lines, and no empty line (30 orbits).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

open Classical in
/-- Support 14, maxLine <= 4, with at least 3 parallel 4-lines in some direction (23 orbits). -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) →
    (∃ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)),
      3 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 14, maxLine <= 4, at most 2 parallel 4-lines per direction, and at most 2 directions
with two parallel 4-lines (21 orbits). -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) →
    (∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)),
      (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card ≤ 2) →
    (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
      2 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card).card ≤ 2 →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 14, maxLine <= 4, at most 2 parallel 4-lines per direction, at least 3 directions
with two parallel 4-lines, and at least one empty affine line (18 orbits). -/
def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) →
    (∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)),
      (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card ≤ 2) →
    3 ≤ (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
      2 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card).card →
    (∃ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)), ∃ r : ZMod 5,
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 0) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 14, maxLine <= 4, at most 2 parallel 4-lines per direction, at least 3 directions
with two parallel 4-lines, and no empty affine line (30 orbits). -/
def H4 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 14 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) →
    (∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)),
      (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card ≤ 2) →
    3 ≤ (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
      2 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card).card →
    (∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)), ∀ r : ZMod 5,
      1 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h1 h2 h3 h4 ψ hψ h14 hP2 hQ hDiff hNo2 hMax4
  by_cases h3p : ∃ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)),
      3 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card
  · exact h1 ψ hψ h14 hP2 hQ hDiff hNo2 hMax4 h3p
  · push Not at h3p
    have hle2 : ∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)),
        (Finset.univ.filter fun r : ZMod 5 =>
          (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card ≤ 2 :=
      fun d hd => by have := h3p d hd; omega
    by_cases hnd : (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
        2 ≤ (Finset.univ.filter fun r : ZMod 5 =>
          (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card).card ≤ 2
    · exact h2 ψ hψ h14 hP2 hQ hDiff hNo2 hMax4 hle2 hnd
    · have hnd3 : 3 ≤ (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
          2 ≤ (Finset.univ.filter fun r : ZMod 5 =>
            (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card).card := by omega
      by_cases hemp : ∃ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)), ∃ r : ZMod 5,
          (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 0
      · exact h3 ψ hψ h14 hP2 hQ hDiff hNo2 hMax4 hle2 hnd3 hemp
      · push Not at hemp
        have hne : ∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)), ∀ r : ZMod 5,
            1 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card :=
          fun d hd r => by have := hemp d hd r; omega
        exact h4 ψ hψ h14 hP2 hQ hDiff hNo2 hMax4 hle2 hnd3 hne

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1
