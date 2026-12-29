import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @derek1403, @justinehler
-- Clean 4-way affine-invariant difference-energy (sum_u |S cap (S+u)|^2) partition of
-- two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4 (k=14, maxLine<=4, maxC4<=2, nd2>=3, noEmp; 30 orbits):
--   H1: sumSq <= 1394 (5 orbits);
--   H2: sumSq in [1395, 1398] (9 orbits);
--   H3: sumSq in [1399, 1406] (9 orbits);
--   H4: sumSq >= 1407 (7 orbits);

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

open Classical in
/-- k=14, maxLine<=4, maxC4<=2, nd2>=3, noEmp; 30 orbits: sumSq <= 1394 (5 orbits). -/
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
    (∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)),
      (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card ≤ 2) →
    3 ≤ (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
      2 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card).card →
    (∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)), ∀ r : ZMod 5,
      1 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) ≤ 1394 →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- k=14, maxLine<=4, maxC4<=2, nd2>=3, noEmp; 30 orbits: 1395 <= sumSq <= 1398 (9 orbits). -/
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
    3 ≤ (({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)).filter fun d =>
      2 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card = 4).card).card →
    (∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)), ∀ r : ZMod 5,
      1 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card) →
    1395 ≤ (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) ≤ 1398 →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- k=14, maxLine<=4, maxC4<=2, nd2>=3, noEmp; 30 orbits: 1399 <= sumSq <= 1406 (9 orbits). -/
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
    (∀ d ∈ ({(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4)} : Finset (ZMod 5 × ZMod 5)), ∀ r : ZMod 5,
      1 ≤ (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ d.1 * x 0 + d.2 * x 1 = r).card) →
    1399 ≤ (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) →
    (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) ≤ 1406 →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- k=14, maxLine<=4, maxC4<=2, nd2>=3, noEmp; 30 orbits: sumSq >= 1407 (7 orbits). -/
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
    1407 ≤ (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  classical
  intro h1 h2 h3 h4 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9
  set s := (∑ u ∈ Finset.univ.erase (0 : F2), (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ ψ (x + u) ≠ 0).card ^ 2)
  by_cases hs1 : s ≤ 1394
  · exact h1 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 hs1
  ·
    by_cases hs2 : s ≤ 1398
    · exact h2 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 (by omega) hs2
    ·
      by_cases hs3 : s ≤ 1406
      · exact h3 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 (by omega) hs3
      · exact h4 ψ hψ e1 e2 e3 e4 e5 e6 e7 e8 e9 (by omega)

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
