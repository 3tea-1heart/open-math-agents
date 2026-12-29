import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H4.R1.H3
-- Credit: @pokemonlover1234
--
-- Losslessly splits leaf H4.R1.H3 (wp < vp, coprime, (c.filter (< v)).card <= 2) into four
-- memory-safe structural subleaves:
-- 1. H1: (c.filter (< v)).card = 2 (forces bf = 0 whenever Lc is all v, pruning allv_side My/yM).
-- 2. H2: (c.filter (< v)).card = 1 and min(c) < min(b) (forces Lc all v, pruning gc_nondeg/sp1/My).
-- 3. H3: (c.filter (< v)).card = 1, min(b) <= min(c), and >= 3 parts < w and <= w - 2 in b
--        (prunes allw, sp1, and allv_side_yM).
-- 4. H4: (c.filter (< v)).card = 1, min(b) <= min(c), and (<= 2 parts < w or <= 2 parts <= w - 2 in b)
--        (prunes allv_side_yM).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Subleaf H1: `(c.filter (· < v)).card = 2`. -/
def H1 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c → 3 ∉ a →
    2 ≤ (b.filter (3 ≤ ·)).card → 2 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c →
    (∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ < x₂) →
    (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂) →
    ((∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ + 2 ≤ x₂) ∨ (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ + 2 ≤ y₂)) →
    ∀ w wp v vp : ℕ,
      w ∈ b → (∀ x ∈ b, x ≤ w) → wp ∈ b.erase w → (∀ x ∈ b.erase w, x ≤ wp) →
      v ∈ c → (∀ y ∈ c, y ≤ v) → vp ∈ c.erase v → (∀ y ∈ c.erase v, y ≤ vp) →
      wp < vp →
      (∀ M : ℕ, 2 ≤ M → (∀ x ∈ b.erase w, M ∣ x) → ¬ ∀ y ∈ c.erase v, M ∣ y) →
      (c.filter (· < v)).card = 2 →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H2: `(c.filter (· < v)).card = 1` and `min(c) < min(b)`. -/
def H2 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c → 3 ∉ a →
    2 ≤ (b.filter (3 ≤ ·)).card → 2 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c →
    (∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ < x₂) →
    (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂) →
    ((∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ + 2 ≤ x₂) ∨ (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ + 2 ≤ y₂)) →
    ∀ w wp v vp : ℕ,
      w ∈ b → (∀ x ∈ b, x ≤ w) → wp ∈ b.erase w → (∀ x ∈ b.erase w, x ≤ wp) →
      v ∈ c → (∀ y ∈ c, y ≤ v) → vp ∈ c.erase v → (∀ y ∈ c.erase v, y ≤ vp) →
      wp < vp →
      (∀ M : ℕ, 2 ≤ M → (∀ x ∈ b.erase w, M ∣ x) → ¬ ∀ y ∈ c.erase v, M ∣ y) →
      (c.filter (· < v)).card = 1 →
      ¬ (∃ x ∈ b, ∀ y ∈ c, x ≤ y) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H3: `(c.filter (· < v)).card = 1`, `min(b) ≤ min(c)`, `3 ≤ (b.filter (· < w)).card`, `3 ≤ (b.filter (· + 2 ≤ w)).card`. -/
def H3 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c → 3 ∉ a →
    2 ≤ (b.filter (3 ≤ ·)).card → 2 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c →
    (∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ < x₂) →
    (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂) →
    ((∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ + 2 ≤ x₂) ∨ (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ + 2 ≤ y₂)) →
    ∀ w wp v vp : ℕ,
      w ∈ b → (∀ x ∈ b, x ≤ w) → wp ∈ b.erase w → (∀ x ∈ b.erase w, x ≤ wp) →
      v ∈ c → (∀ y ∈ c, y ≤ v) → vp ∈ c.erase v → (∀ y ∈ c.erase v, y ≤ vp) →
      wp < vp →
      (∀ M : ℕ, 2 ≤ M → (∀ x ∈ b.erase w, M ∣ x) → ¬ ∀ y ∈ c.erase v, M ∣ y) →
      (c.filter (· < v)).card = 1 →
      (∃ x ∈ b, ∀ y ∈ c, x ≤ y) →
      3 ≤ (b.filter (· < w)).card →
      3 ≤ (b.filter (· + 2 ≤ w)).card →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H4: `(c.filter (· < v)).card = 1`, `min(b) ≤ min(c)`, and `(b.filter (· < w)).card ≤ 2 ∨ (b.filter (· + 2 ≤ w)).card ≤ 2`. -/
def H4 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c → 3 ∉ a →
    2 ≤ (b.filter (3 ≤ ·)).card → 2 ≤ (c.filter (3 ≤ ·)).card →
    b ≠ c →
    (∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ < x₂) →
    (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂) →
    ((∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ + 2 ≤ x₂) ∨ (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ + 2 ≤ y₂)) →
    ∀ w wp v vp : ℕ,
      w ∈ b → (∀ x ∈ b, x ≤ w) → wp ∈ b.erase w → (∀ x ∈ b.erase w, x ≤ wp) →
      v ∈ c → (∀ y ∈ c, y ≤ v) → vp ∈ c.erase v → (∀ y ∈ c.erase v, y ≤ vp) →
      wp < vp →
      (∀ M : ℕ, 2 ≤ M → (∀ x ∈ b.erase w, M ∣ x) → ¬ ∀ y ∈ c.erase v, M ∣ y) →
      (c.filter (· < v)).card = 1 →
      (∃ x ∈ b, ∀ y ∈ c, x ≤ y) →
      ((b.filter (· < w)).card ≤ 2 ∨ (b.filter (· + 2 ≤ w)).card ≤ 2) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro h1 h2 h3 h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
    hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv hcv2
  have hcv1 : 1 ≤ (c.filter (· < v)).card := by
    rcases hc_nc with ⟨y₁, hy₁, y₂, hy₂, hy12⟩
    have hy1v : y₁ < v := lt_of_lt_of_le hy12 (hv_le y₂ hy₂)
    have hmem : y₁ ∈ c.filter (· < v) := Multiset.mem_filter.mpr ⟨hy₁, hy1v⟩
    exact Multiset.card_pos.mpr (fun h0 => by rw [h0] at hmem; simp at hmem)
  by_cases h2c : (c.filter (· < v)).card = 2
  · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
      hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv h2c
  · have h1c' : (c.filter (· < v)).card = 1 := by omega
    by_cases hminb : ∃ x ∈ b, ∀ y ∈ c, x ≤ y
    · by_cases hbw3 : 3 ≤ (b.filter (· < w)).card ∧ 3 ≤ (b.filter (· + 2 ≤ w)).card
      · exact h3 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
          hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv
          h1c' hminb hbw3.1 hbw3.2
      · exact h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
          hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv
          h1c' hminb (by omega)
    · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
        hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv
        h1c' hminb

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1
