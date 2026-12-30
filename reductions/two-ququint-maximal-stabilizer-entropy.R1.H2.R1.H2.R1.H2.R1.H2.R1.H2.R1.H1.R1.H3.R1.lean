import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @derek1403, @justinehler
-- Clean 2-way affine-invariant vw2 partition of
-- two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3 (B2_S1_T3 (9 orbs)):
--   H1: vw2 <= 139655 (4 orbs);
--   H2: vw2 >= 139656 (5 orbs);

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

open Classical in
/-- B2_S1_T3 (9 orbs): vw2 <= 139655 (4 orbs). -/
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
    (∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4) →
    (∃ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card = 5) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) ≤ 1402 →
    10863 ≤ (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) ≤ 10874 →
    (∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0), (∑ u ∈ Finset.univ.erase (0 : F2), if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ ψ (y + u) ≠ 0).card else 0) ^ 2) ≤ 139655 →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- B2_S1_T3 (9 orbs): vw2 >= 139656 (5 orbs). -/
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
    (∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4) →
    (∃ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card = 5) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) ≤ 1402 →
    10863 ≤ (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 3) ≤ 10874 →
    139656 ≤ (∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0), (∑ u ∈ Finset.univ.erase (0 : F2), if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ ψ (y + u) ≠ 0).card else 0) ^ 2) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  classical
  intro h1 h2 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  set s := (∑ x ∈ Finset.univ.filter (fun z : F2 => ψ z ≠ 0), (∑ u ∈ Finset.univ.erase (0 : F2), if ψ (x + u) ≠ 0 then (Finset.univ.filter fun y : F2 => ψ y ≠ 0 ∧ ψ (y + u) ≠ 0).card else 0) ^ 2)
  by_cases hs1 : s ≤ 139655
  · exact h1 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 hs1
  · exact h2 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 (by omega)

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
