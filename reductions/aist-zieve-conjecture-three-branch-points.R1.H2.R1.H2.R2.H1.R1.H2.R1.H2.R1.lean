import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @pokemonlover1234
--
-- Losslessly splits the final genus-1 r(a) = 2 branch H2 (9 <= d, a = (p, q, 1^s),
-- 2 notin a, r(b), r(c) >= 2, both b and c have a cycle >= 3, and either one side is
-- const+1 or one side has 1 and both sides have spread 1) into four disjoint terminal
-- leaves so every leaf compiles with comfortable RAM margin (< 12 GiB RSS on 4 threads):
-- 1. H1 (K1): one side has 1 and the other has max <= 3 with a unique 3-cycle.
-- 2. H2 (Spread-1, K2, or w = v = 3): non-K1, either non-const+1 spread-1, or a const+1
--    side hitting K2 (3 in a and 3 in that side) or having max <= 3 on both sides.
-- 3. H3 (Const+1 with m >= 2, w + v >= 7): non-K1, non-K2, not both max <= 3, and at least
--    one const+1 side has >= 2 fixed points.
-- 4. H4 (Const+1 with m = 1, w + v >= 7): non-K1, at least one side is const+1, and every
--    const+1 side has a unique fixed point, avoids K2, and satisfies w + v >= 7.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

def H1 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    (1 ∈ b ∨ 1 ∈ c) →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    ((1 ∈ b ∧ (∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1) ∨
     (1 ∈ c ∧ (∀ x ∈ b, x ≤ 3) ∧ b.count 3 = 1)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

def H2 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    (1 ∈ b ∨ 1 ∈ c) →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    ¬ (1 ∈ b ∧ (∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1) →
    ¬ (1 ∈ c ∧ (∀ x ∈ b, x ≤ 3) ∧ b.count 3 = 1) →
    ((¬ (∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∧
      ¬ (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) ∧
      ((1 ∈ b ∧ 1 ∉ c ∧ ∃ w v, 3 ≤ w ∧ 3 ≤ v ∧
          (∀ x ∈ b.erase 1, x = w ∨ x = w - 1) ∧ (∀ y ∈ c, y = v ∨ y = v - 1)) ∨
       (1 ∈ c ∧ 1 ∉ b ∧ ∃ w v, 3 ≤ w ∧ 3 ≤ v ∧
          (∀ x ∈ c.erase 1, x = w ∨ x = w - 1) ∧ (∀ y ∈ b, y = v ∨ y = v - 1)))) ∨
     ((∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∧
        ((3 ∈ a ∧ 3 ∈ b) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)))) ∨
     ((∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) ∧
        ((3 ∈ a ∧ 3 ∈ c) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3))))) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

def H3 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    (1 ∈ b ∨ 1 ∈ c) →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    ¬ (1 ∈ b ∧ (∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1) →
    ¬ (1 ∈ c ∧ (∀ x ∈ b, x ≤ 3) ∧ b.count 3 = 1) →
    ¬ ((∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∧
        ((3 ∈ a ∧ 3 ∈ b) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)))) →
    ¬ ((∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) ∧
        ((3 ∈ a ∧ 3 ∈ c) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)))) →
    (((∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∧ 2 ≤ b.count 1) ∨
     ((∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) ∧ 2 ≤ c.count 1)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

def H4 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    2 ≤ (b.filter (2 ≤ ·)).card → 2 ≤ (c.filter (2 ≤ ·)).card →
    (1 ∈ b ∨ 1 ∈ c) →
    1 ≤ (b.filter (3 ≤ ·)).card → 1 ≤ (c.filter (3 ≤ ·)).card →
    ¬ (1 ∈ b ∧ (∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1) →
    ¬ (1 ∈ c ∧ (∀ x ∈ b, x ≤ 3) ∧ b.count 3 = 1) →
    ((∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∨
     (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1)) →
    ¬ ((∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∧
        ((3 ∈ a ∧ 3 ∈ b) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) ∨ 2 ≤ b.count 1)) →
    ¬ ((∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) ∧
        ((3 ∈ a ∧ 3 ∈ c) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) ∨ 2 ≤ c.count 1)) →
    2 ≤ a.lcm → 2 ≤ b.lcm → 2 ≤ c.lcm →
    ((1 - 1 / (a.lcm : ℚ)) + (1 - 1 / (b.lcm : ℚ)) + (1 - 1 / (c.lcm : ℚ)) ≠ 2) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c hspec hal hbl hcl hlcm
  by_cases hk1b : 1 ∈ b ∧ (∀ y ∈ c, y ≤ 3) ∧ c.count 3 = 1
  · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c (Or.inl hk1b) hal hbl hcl hlcm
  · by_cases hk1c : 1 ∈ c ∧ (∀ x ∈ b, x ≤ 3) ∧ b.count 3 = 1
    · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c (Or.inr hk1c) hal hbl hcl hlcm
    · by_cases hconst : (∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∨ (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1)
      · by_cases hh2b : (∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∧
            ((3 ∈ a ∧ 3 ∈ b) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)))
        · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c hk1b hk1c
            (Or.inr (Or.inl hh2b)) hal hbl hcl hlcm
        · by_cases hh2c : (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) ∧
              ((3 ∈ a ∧ 3 ∈ c) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)))
          · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c hk1b hk1c
              (Or.inr (Or.inr hh2c)) hal hbl hcl hlcm
          · by_cases hh3b : (∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∧ 2 ≤ b.count 1
            · exact h3 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c hk1b hk1c
                hh2b hh2c (Or.inl hh3b) hal hbl hcl hlcm
            · by_cases hh3c : (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) ∧ 2 ≤ c.count 1
              · exact h3 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c hk1b hk1c
                  hh2b hh2c (Or.inr hh3c) hal hbl hcl hlcm
              · have hnhb : ¬ ((∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) ∧
                    ((3 ∈ a ∧ 3 ∈ b) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) ∨ 2 ≤ b.count 1)) := by
                  rintro ⟨hcb, h1 | h2 | h3⟩
                  · exact hh2b ⟨hcb, Or.inl h1⟩
                  · exact hh2b ⟨hcb, Or.inr h2⟩
                  · exact hh3b ⟨hcb, h3⟩
                have hnhc : ¬ ((∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) ∧
                    ((3 ∈ a ∧ 3 ∈ c) ∨ ((∀ x ∈ b, x ≤ 3) ∧ (∀ y ∈ c, y ≤ 3)) ∨ 2 ≤ c.count 1)) := by
                  rintro ⟨hcc, h1 | h2 | h3⟩
                  · exact hh2c ⟨hcc, Or.inl h1⟩
                  · exact hh2c ⟨hcc, Or.inr h2⟩
                  · exact hh3c ⟨hcc, h3⟩
                exact h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c hk1b hk1c
                  hconst hnhb hnhc hal hbl hcl hlcm
      · have hnb : ¬ (∃ w, 3 ≤ w ∧ ∀ x ∈ b, x = w ∨ x = 1) := fun h => hconst (Or.inl h)
        have hnc : ¬ (∃ v, 3 ≤ v ∧ ∀ y ∈ c, y = v ∨ y = 1) := fun h => hconst (Or.inr h)
        rcases hspec with hcb | hcc | hsp1 | hsp2
        · exact False.elim (hnb hcb)
        · exact False.elim (hnc hcc)
        · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c hk1b hk1c
            (Or.inl ⟨hnb, hnc, Or.inl hsp1⟩) hal hbl hcl hlcm
        · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a hrb2 hrc2 h1bc hr3b hr3c hk1b hk1c
            (Or.inl ⟨hnb, hnc, Or.inr hsp2⟩) hal hbl hcl hlcm

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H2_R1_H2_R1
