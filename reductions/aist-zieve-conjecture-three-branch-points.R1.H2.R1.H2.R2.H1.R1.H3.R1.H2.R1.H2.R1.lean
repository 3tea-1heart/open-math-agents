import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H2
-- Credit: @pokemonlover1234
--
-- Losslessly splits leaf H2 (two-sided genus-1 q >= 4 with b constant m^r) into four
-- balanced, memory-safe structural subleaves matching the four disjoint proof engines:
-- 1. H1: c constant (Piece A1), |c| = 3 (closed-form), or (m = 3 and all parts of c <= 3).
-- 2. H2: |c| >= 4, c non-constant, and a common divisor M >= 2 divides m and all parts of c.
-- 3. H3: |c| >= 4, c non-constant, coprime, not (m = 3, c <= 3), with min(c) < m and min(c) | m (cf2).
-- 4. H4: |c| >= 4, c non-constant, coprime, not (m = 3, c <= 3), complement (cf1).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Subleaf H1: `c` constant, coprime `|c| = 3`, or `m = 3` with `c ⊆ {2, 3}`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c →
    3 ∉ a →
    2 ≤ (b.filter (3 ≤ ·)).card → 2 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c →
    (∃ m : ℕ, ∀ x ∈ b, x = m) →
    ((∃ m2 : ℕ, ∀ y ∈ c, y = m2) ∨
      ((∀ M : ℕ, 2 ≤ M → (∀ x ∈ b, M ∣ x) → ¬ ∀ y ∈ c, M ∣ y) ∧
        (c.card = 3 ∨ (3 ∈ b ∧ ∀ y ∈ c, y ≤ 3)))) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H2: `c` non-constant and `∃ M ≥ 2` dividing `b` and `c`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c →
    3 ∉ a →
    2 ≤ (b.filter (3 ≤ ·)).card → 2 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c →
    (∃ m : ℕ, ∀ x ∈ b, x = m) →
    (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂) →
    (∃ M : ℕ, 2 ≤ M ∧ (∀ x ∈ b, M ∣ x) ∧ (∀ y ∈ c, M ∣ y)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H3: `4 ≤ c.card`, coprime, not `(m = 3, c ≤ 3)`, with `min(c) < m ∧ min(c) ∣ m` (`cf2`). -/
def H3 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c →
    3 ∉ a →
    2 ≤ (b.filter (3 ≤ ·)).card → 2 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c →
    (∃ m : ℕ, ∀ x ∈ b, x = m) →
    4 ≤ c.card →
    (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂) →
    (∀ M : ℕ, 2 ≤ M → (∀ x ∈ b, M ∣ x) → ¬ ∀ y ∈ c, M ∣ y) →
    ¬ (3 ∈ b ∧ ∀ y ∈ c, y ≤ 3) →
    (∃ u ∈ c, (∀ y ∈ c, u ≤ y) ∧ (∀ x ∈ b, u < x ∧ u ∣ x)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H4: `4 ≤ c.card`, coprime, not `(m = 3, c ≤ 3)`, and `¬(min(c) < m ∧ min(c) ∣ m)` (`cf1`). -/
def H4 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c →
    3 ∉ a →
    2 ≤ (b.filter (3 ≤ ·)).card → 2 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c →
    (∃ m : ℕ, ∀ x ∈ b, x = m) →
    4 ≤ c.card →
    (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂) →
    (∀ M : ℕ, 2 ≤ M → (∀ x ∈ b, M ∣ x) → ¬ ∀ y ∈ c, M ∣ y) →
    ¬ (3 ∈ b ∧ ∀ y ∈ c, y ≤ 3) →
    ¬ (∃ u ∈ c, (∀ y ∈ c, u ≤ y) ∧ (∀ x ∈ b, u < x ∧ u ∣ x)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hbcst
  by_cases hccst : ∃ m2 : ℕ, ∀ y ∈ c, y = m2
  · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hbcst (Or.inl hccst)
  · have hc_nc : ∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂ := by
      have hc_ne : c ≠ 0 := fun h0 => by rw [h0, Multiset.card_zero] at hc3; omega
      rcases Multiset.exists_mem_of_ne_zero hc_ne with ⟨u, hu⟩
      have hex : ∃ w ∈ c, w ≠ u := by
        by_contra hall
        exact hccst ⟨u, fun y hy => by by_contra hne'; exact hall ⟨y, hy, hne'⟩⟩
      rcases hex with ⟨w, hw, hwu⟩
      by_cases hlt : u < w
      · exact ⟨u, hu, w, hw, hlt⟩
      · exact ⟨w, hw, u, hu, by omega⟩
    by_cases hmdiv : ∃ M : ℕ, 2 ≤ M ∧ (∀ x ∈ b, M ∣ x) ∧ (∀ y ∈ c, M ∣ y)
    · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hbcst hc_nc hmdiv
    · have hnot_mdiv : ∀ M : ℕ, 2 ≤ M → (∀ x ∈ b, M ∣ x) → ¬ ∀ y ∈ c, M ∣ y := fun M hM hMb hMc =>
        hmdiv ⟨M, hM, hMb, hMc⟩
      by_cases hc3_eq : c.card = 3
      · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hbcst
          (Or.inr ⟨hnot_mdiv, Or.inl hc3_eq⟩)
      · have hc4 : 4 ≤ c.card := by omega
        by_cases hm3 : 3 ∈ b ∧ ∀ y ∈ c, y ≤ 3
        · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hbcst
            (Or.inr ⟨hnot_mdiv, Or.inr hm3⟩)
        · by_cases hcf2 : ∃ u ∈ c, (∀ y ∈ c, u ≤ y) ∧ (∀ x ∈ b, u < x ∧ u ∣ x)
          · exact h3 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hbcst
              hc4 hc_nc hnot_mdiv hm3 hcf2
          · exact h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hbcst
              hc4 hc_nc hnot_mdiv hm3 hcf2

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1
