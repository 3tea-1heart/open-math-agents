import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1

-- Credit: @derek1403, @justinehler
-- Clean 3-way affine-invariant vw2 partition of
-- two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2 (B4_S1_T2 (9 orbs)):
--   H1: vw2 <= 138828 (3 orbs);
--   H2: vw2 in [138829, 138845] (2 orbs);
--   H3: vw2 >= 138846 (4 orbs);

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

open Classical in
/-- B4_S1_T2 (9 orbs): vw2 <= 138828 (3 orbs). -/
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
    (∀ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card ≤ 4) →
    (∃ a b r0 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5) →
    (∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 3) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) ≤ 1398 →
    10767 ≤ (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) ≤ 10778 →
    (∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0), (∑ u ∈ Finset.univ.erase (0 : F2), if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ ψ (y + u) ≠ 0).card else 0) ^ 2) ≤ 138828 →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- B4_S1_T2 (9 orbs): 138829 <= vw2 <= 138845 (2 orbs). -/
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
    (∀ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card ≤ 4) →
    (∃ a b r0 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5) →
    (∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 3) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) ≤ 1398 →
    10767 ≤ (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) ≤ 10778 →
    138829 ≤ (∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0), (∑ u ∈ Finset.univ.erase (0 : F2), if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ ψ (y + u) ≠ 0).card else 0) ^ 2) →
    (∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0), (∑ u ∈ Finset.univ.erase (0 : F2), if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ ψ (y + u) ≠ 0).card else 0) ^ 2) ≤ 138845 →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- B4_S1_T2 (9 orbs): vw2 >= 138846 (4 orbs). -/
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
    (∀ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card ≤ 4) →
    (∃ a b r0 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5) →
    (∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 3) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) ≤ 1398 →
    10767 ≤ (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) ≤ 10778 →
    138846 ≤ (∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0), (∑ u ∈ Finset.univ.erase (0 : F2), if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ ψ (y + u) ≠ 0).card else 0) ^ 2) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  set s := (∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0), (∑ u ∈ Finset.univ.erase (0 : F2), if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ ψ (y + u) ≠ 0).card else 0) ^ 2)
  by_cases hs1 : s ≤ 138828
  · exact h1 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 hs1
  ·
    by_cases hs2 : s ≤ 138845
    · exact h2 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 (by omega) hs2
    · exact h3 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 (by omega)

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
