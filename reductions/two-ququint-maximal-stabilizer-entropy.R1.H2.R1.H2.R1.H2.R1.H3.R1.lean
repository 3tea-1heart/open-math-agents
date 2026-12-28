import OMAReductions.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1

-- Credit: @derek1403, @justinehler
-- Clean 4-way affine-invariant geometric partition of two-ququint-maximal-stabilizer-entropy.R1.H2.R1.H2.R1.H2.R1.H3
-- (|supp psi| = 15, no two empty parallel lines; 318 affine orbits total):
--   H1: exists two parallel 5-point affine lines (26 affine orbits);
--   H2: no two parallel 5-lines, and exists two intersecting 5-point affine lines (162 affine orbits);
--   H3: unique 5-point affine line (104 affine orbits);
--   H4: no 5-point affine line, i.e. maxLine <= 4 (26 affine orbits).

namespace OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1

open OMA.S_two_ququint_maximal_stabilizer_entropy
open scoped BigOperators

private lemma line_card_le_five (ψ : F2 → ℂ) [DecidablePred fun x : F2 => ψ x ≠ 0]
    (a b r : ZMod 5) (hab : a ≠ 0 ∨ b ≠ 0) :
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 5 := by
  have hsub : (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r) ⊆
      (Finset.univ.filter fun x : F2 => a * x 0 + b * x 1 = r) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
  have hfive : ∀ a' b' r' : ZMod 5, (a' ≠ 0 ∨ b' ≠ 0) →
      (Finset.univ.filter fun x : F2 => a' * x 0 + b' * x 1 = r').card = 5 := by decide
  exact (Finset.card_le_card hsub).trans_eq (hfive a b r hab)

open Classical in
/-- Support 15 with two parallel 5-point affine lines (26 affine orbits). -/
def H1 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 15 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (25 * (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) - 1) ^ 2 +
      ∑ a : ZMod 5, ∑ b : ZMod 5,
        (25 * (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
          ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
            ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) - 1) ^ 2 < (576 / 25 : ℝ) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (∃ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ r1 ≠ r0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 5) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 15 with no two parallel 5-lines and two intersecting 5-point affine lines (162 orbits). -/
def H2 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 15 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (25 * (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) - 1) ^ 2 +
      ∑ a : ZMod 5, ∑ b : ZMod 5,
        (25 * (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
          ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
            ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) - 1) ^ 2 < (576 / 25 : ℝ) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4) →
    (∃ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card = 5) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 15 with a unique 5-point affine line (104 affine orbits). -/
def H3 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 15 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (25 * (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) - 1) ^ 2 +
      ∑ a : ZMod 5, ∑ b : ZMod 5,
        (25 * (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
          ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
            ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) - 1) ^ 2 < (576 / 25 : ℝ) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (∀ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card ≤ 4) →
    (∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4) →
    (∃ a b r0 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5) →
    (49 / 625 : ℝ) ≤ purity ψ

open Classical in
/-- Support 15 with maxLine <= 4 (26 affine orbits). -/
def H4 : Prop :=
  ∀ ψ : F2 → ℂ, IsNormalized ψ →
    (Finset.univ.filter fun x : F2 => ψ x ≠ 0).card = 15 →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) < (37 / 325 : ℝ) →
    (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) ^ 2 +
      2 * ∑ u ∈ Finset.univ.erase (0 : F2), (∑ x : F2, ‖ψ (x + u)‖ ^ 2 * ‖ψ x‖ ^ 2) ^ 2 <
        (49 / 625 : ℝ) →
    (∀ u : F2, u ≠ 0 → ∃ x : F2, ψ (x + u) ≠ 0 ∧ ψ x ≠ 0) →
    (∀ a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      4 ≤ (Finset.univ.filter fun r : ZMod 5 =>
        ∃ x : F2, ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card) →
    (∀ a b : ZMod 5,
      (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
        ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
          ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) < (37 / 325 : ℝ)) →
    (25 * (∑ x : F2, (‖ψ x‖ ^ 2) ^ 2) - 1) ^ 2 +
      ∑ a : ZMod 5, ∑ b : ZMod 5,
        (25 * (∑ k : F2, (‖(1 / 5 : ℂ) * ∑ x : F2,
          ω ^ (-(3 * a * (x 0) ^ 2 + b * x 0 * x 1 + a * (x 1) ^ 2)).val *
            ψ x * ω ^ (dot k x).val‖ ^ 2) ^ 2) - 1) ^ 2 < (576 / 25 : ℝ) →
    (32 / 125 : ℝ) <
      (∑ a : ZMod 5, ∑ a' : ZMod 5,
        ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
          ψ (fun i => if i = 0 then a else b)‖ ^ 2) →
    (∑ a : ZMod 5, ∑ a' : ZMod 5,
      ‖∑ b : ZMod 5, star (ψ fun i => if i = 0 then a' else b) *
        ψ (fun i => if i = 0 then a else b)‖ ^ 2) < (13 / 25 : ℝ) →
    (∀ a b r : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r).card ≤ 4) →
    (49 / 625 : ℝ) ≤ purity ψ

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1.H3 := by
  classical
  intro h1 h2 h3 h4 ψ hψ h15 hP2 hQ hDiff hNo2 hMub hVar hRlo hRhi
  by_cases hline5 : ∃ a b r0 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧
      (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5
  · by_cases hpar5 : ∃ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) ∧ r1 ≠ r0 ∧
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 ∧
        (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card = 5
    · exact h1 ψ hψ h15 hP2 hQ hDiff hNo2 hMub hVar hRlo hRhi hpar5
    · push Not at hpar5
      have hnopar5 : ∀ a b r0 r1 : ZMod 5, (a ≠ 0 ∨ b ≠ 0) → r1 ≠ r0 →
          (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r0).card = 5 →
          (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a * x 0 + b * x 1 = r1).card ≤ 4 := by
        intro a b r0 r1 hab hr10 hc0
        have hle5 := line_card_le_five ψ a b r1 hab
        have hne5 := hpar5 a b r0 r1 hab hr10 hc0
        omega
      by_cases hint5 : ∃ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 ∧
          (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 ∧
          (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card = 5
      · exact h2 ψ hψ h15 hP2 hQ hDiff hNo2 hMub hVar hRlo hRhi hnopar5 hint5
      · push Not at hint5
        have hnoint5 : ∀ a1 b1 r1 a2 b2 r2 : ZMod 5, a1 * b2 - b1 * a2 ≠ 0 →
            (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a1 * x 0 + b1 * x 1 = r1).card = 5 →
            (Finset.univ.filter fun x : F2 => ψ x ≠ 0 ∧ a2 * x 0 + b2 * x 1 = r2).card ≤ 4 := by
          intro a1 b1 r1 a2 b2 r2 hdet hc1
          have hab2 : a2 ≠ 0 ∨ b2 ≠ 0 := by
            by_contra h; push Not at h; apply hdet; rw [h.1, h.2]; ring
          have hle5 := line_card_le_five ψ a2 b2 r2 hab2
          have hne5 := hint5 a1 b1 r1 a2 b2 r2 hdet hc1
          omega
        exact h3 ψ hψ h15 hP2 hQ hDiff hNo2 hMub hVar hRlo hRhi hnoint5 hnopar5 hline5
  · push Not at hline5
    refine h4 ψ hψ h15 hP2 hQ hDiff hNo2 hMub hVar hRlo hRhi (fun a b r hab => ?_)
    have hle5 := line_card_le_five ψ a b r hab
    have hne5 := hline5 a b r hab
    omega

end OMA.R_two_ququint_maximal_stabilizer_entropy_R1_H2_R1_H2_R1_H2_R1_H3_R1
