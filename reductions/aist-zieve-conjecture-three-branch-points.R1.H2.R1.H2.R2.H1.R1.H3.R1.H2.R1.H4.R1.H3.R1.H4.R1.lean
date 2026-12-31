import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H4.R1.H3.R1.H4
-- Credit: @pokemonlover1234
--
-- Losslessly splits leaf H4.R1.H3.R1.H4 into four memory-safe structural subleaves:
-- 1. H1: 3 <= (b.filter (< w)).card and (b.filter (.+2 <= w)).card <= 2 (prunes allw and allv_side_yM).
-- 2. H2: (b.filter (< w)).card = 1 (forces Lb all w, pruning allv_side and sp1).
-- 3. H3: (b.filter (< w)).card = 2 and M0 does not divide all of b.erase w (forces cf = 0, pruning allv_side).
-- 4. H4: (b.filter (< w)).card = 2 and M0 divides all of b.erase w (forces bf = {M0}, pruning allw and allv_side_yM).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

/-- Subleaf H1: `3 ≤ (b.filter (· < w)).card` and `(b.filter (· + 2 ≤ w)).card ≤ 2`. -/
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
      (c.filter (· < v)).card = 1 →
      (∃ x ∈ b, ∀ y ∈ c, x ≤ y) →
      3 ≤ (b.filter (· < w)).card →
      (b.filter (· + 2 ≤ w)).card ≤ 2 →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H2: `(b.filter (· < w)).card = 1`. -/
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
      (∃ x ∈ b, ∀ y ∈ c, x ≤ y) →
      (b.filter (· < w)).card = 1 →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H3: `(b.filter (· < w)).card = 2` and `min(b.erase w)` does not divide all of `b.erase w`. -/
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
      (b.filter (· < w)).card = 2 →
      ¬ (∃ m ∈ b.erase w, (∀ x ∈ b.erase w, m ≤ x) ∧ ∀ x ∈ b.erase w, m ∣ x) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H4: `(b.filter (· < w)).card = 2` and `min(b.erase w)` divides all of `b.erase w`. -/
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
      (b.filter (· < w)).card = 2 →
      (∃ m ∈ b.erase w, (∀ x ∈ b.erase w, m ≤ x) ∧ ∀ x ∈ b.erase w, m ∣ x) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
    hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv hcv1 hminb hbw_or
  have hbw1 : 1 ≤ (b.filter (· < w)).card := by
    rcases hb_nc with ⟨x₁, hx₁, x₂, hx₂, hx12⟩
    have hx1w : x₁ < w := lt_of_lt_of_le hx12 (hw_le x₂ hx₂)
    have hmem : x₁ ∈ b.filter (· < w) := Multiset.mem_filter.mpr ⟨hx₁, hx1w⟩
    exact Multiset.card_pos.mpr (fun h0 => by rw [h0] at hmem; simp at hmem)
  by_cases hbw3 : 3 ≤ (b.filter (· < w)).card
  · have hsp2b : (b.filter (· + 2 ≤ w)).card ≤ 2 := by
      rcases hbw_or with hle2 | hsp
      · omega
      · exact hsp
    exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
      hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv
      hcv1 hminb hbw3 hsp2b
  · by_cases hbw_eq1 : (b.filter (· < w)).card = 1
    · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
        hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv
        hcv1 hminb hbw_eq1
    · have hbw_eq2 : (b.filter (· < w)).card = 2 := by omega
      by_cases hmdvd : ∃ m ∈ b.erase w, (∀ x ∈ b.erase w, m ≤ x) ∧ ∀ x ∈ b.erase w, m ∣ x
      · exact h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
          hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv
          hcv1 hminb hbw_eq2 hmdvd
      · exact h3 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
          hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv
          hcv1 hminb hbw_eq2 hmdvd

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1
