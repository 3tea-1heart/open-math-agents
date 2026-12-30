import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H4.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1.H4
-- Credit: @pokemonlover1234
--
-- Losslessly splits leaf H4 (two-sided genus-1 q >= 4, both b and c non-constant with
-- max spread >= 2) into three memory-safe structural subleaves after orienting WLOG wp <= vp
-- (where w >= wp are the two largest parts of b and v >= vp are the two largest parts of c):
-- 1. H1: wp = vp, or M | (b.erase w + c.erase v), or generic non-degenerate (at least 3 parts
--    < v in c, at least 3 parts < w in b, and not both <= 2 parts <= max - 2).
-- 2. H2: wp < vp, coprime, at least 3 parts < v in c (so allv is impossible), and b/c in
--    the allw or sp1 degenerate range.
-- 3. H3: wp < vp, coprime, and at most 2 parts < v in c (the allv range).

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1

open Equiv Equiv.Perm
open OMA.S_aist_zieve_conjecture_three_branch_points

private lemma swap_bc {d : ℕ} {a b c : Multiset ℕ}
    (h : ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z) :
    ∃ x y z : Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = c ∧ fullCycleType z = b ∧
      x * y * z = 1 ∧ Transitive x y z := by
  rcases h with ⟨x, y, z, hx, hy, hz, hxyz, htr⟩
  refine ⟨x⁻¹, z⁻¹, y⁻¹, by rw [← hx]; simp [fullCycleType], by rw [← hz]; simp [fullCycleType],
    by rw [← hy]; simp [fullCycleType], ?_, ?_⟩
  · have h1 : y * z = x⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hxyz)
    have h2 : z⁻¹ * y⁻¹ = x := by
      have := congrArg Inv.inv h1
      simpa [mul_inv_rev] using this
    rw [mul_assoc, h2, inv_mul_cancel]
  · intro i j
    rcases htr i j with ⟨g, hg, hgj⟩
    refine ⟨g, ?_, hgj⟩
    have hsub : Subgroup.closure ({x, y, z} : Set (Perm (Fin d))) ≤
        Subgroup.closure ({x⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d))) := by
      rw [Subgroup.closure_le]
      intro u hu
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
      rcases hu with rfl | rfl | rfl
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({u⁻¹, z⁻¹, y⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, z⁻¹, u⁻¹} : Set (Perm (Fin d)))))
      · simpa using Subgroup.inv_mem _
          (Subgroup.subset_closure (by simp : u⁻¹ ∈ ({x⁻¹, u⁻¹, y⁻¹} : Set (Perm (Fin d)))))
    exact hsub hg

private lemma multiset_exists_max {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ mx ∈ s, ∀ x ∈ s, x ≤ mx := by
  induction s using Multiset.induction with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, by simp, fun x hx => by simp at hx; omega⟩
    · rcases ih ht with ⟨mx, hmx, hle⟩
      refine ⟨max a mx, ?_, ?_⟩
      · by_cases h : mx ≤ a
        · rw [max_eq_left h]; exact Multiset.mem_cons_self a t
        · rw [max_eq_right (by omega)]; exact Multiset.mem_cons_of_mem hmx
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact le_trans (hle x hx') (le_max_right _ _)

/-- Subleaf H1: `wp = vp`, `M ∣ all`, or generic non-degenerate (`allv`/`allw`/`sp1` impossible). -/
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
      wp ≤ vp →
      (wp = vp ∨
        (∃ M : ℕ, 2 ≤ M ∧ (∀ x ∈ b.erase w, M ∣ x) ∧ (∀ y ∈ c.erase v, M ∣ y)) ∨
        (3 ≤ (c.filter (· < v)).card ∧ 3 ≤ (b.filter (· < w)).card ∧
          (3 ≤ (b.filter (· + 2 ≤ w)).card ∨ 3 ≤ (c.filter (· + 2 ≤ v)).card))) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H2: `wp < vp`, coprime, `3 ≤ (c.filter (· < v)).card` (`allv` impossible), `allw`/`sp1` range. -/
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
      3 ≤ (c.filter (· < v)).card →
      ((b.filter (· < w)).card ≤ 2 ∨
        ((b.filter (· + 2 ≤ w)).card ≤ 2 ∧ (c.filter (· + 2 ≤ v)).card ≤ 2)) →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

/-- Subleaf H3: `wp < vp`, coprime, and `(c.filter (· < v)).card ≤ 2` (`allv` range). -/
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
      (c.filter (· < v)).card ≤ 2 →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H4 := by
  intro h1 h2 h3
  have dispatch_ordered :
      ∀ {d : ℕ}, 9 ≤ d → ∀ {a b c : Multiset ℕ},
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
      ∀ {w wp v vp : ℕ},
      w ∈ b → (∀ x ∈ b, x ≤ w) → wp ∈ b.erase w → (∀ x ∈ b.erase w, x ≤ wp) →
      v ∈ c → (∀ y ∈ c, y ≤ v) → vp ∈ c.erase v → (∀ y ∈ c.erase v, y ≤ vp) →
      wp ≤ vp →
      ∃ x y z : Equiv.Perm (Fin d),
        fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
        x * y * z = 1 ∧ Transitive x y z := by
    intro d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
      hb_nc hc_nc hsp2 w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hcmp
    by_cases heq : wp = vp
    · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hb_nc hc_nc hsp2
        w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hcmp (Or.inl heq)
    · have hlt : wp < vp := by omega
      by_cases hmdiv : ∃ M : ℕ, 2 ≤ M ∧ (∀ x ∈ b.erase w, M ∣ x) ∧ (∀ y ∈ c.erase v, M ∣ y)
      · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hb_nc hc_nc hsp2
          w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hcmp (Or.inr (Or.inl hmdiv))
      · have hnot_mdiv : ∀ M : ℕ, 2 ≤ M → (∀ x ∈ b.erase w, M ∣ x) → ¬ ∀ y ∈ c.erase v, M ∣ y :=
          fun M hM hMb hMc => hmdiv ⟨M, hM, hMb, hMc⟩
        by_cases hcv : 3 ≤ (c.filter (· < v)).card
        · by_cases hgen : 3 ≤ (b.filter (· < w)).card ∧
              (3 ≤ (b.filter (· + 2 ≤ w)).card ∨ 3 ≤ (c.filter (· + 2 ≤ v)).card)
          · exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hb_nc hc_nc hsp2
              w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hcmp (Or.inr (Or.inr ⟨hcv, hgen.1, hgen.2⟩))
          · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hb_nc hc_nc hsp2
              w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv hcv (by omega)
        · exact h3 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hb_nc hc_nc hsp2
            w wp v vp hw hw_le hwp hwp_le hv hv_le hvp hvp_le hlt hnot_mdiv (by omega)
  intro d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hb_nc hc_nc hsp2
  have hb_ne : b ≠ 0 := fun h0 => by rw [h0, Multiset.card_zero] at hb3; omega
  have hc_ne : c ≠ 0 := fun h0 => by rw [h0, Multiset.card_zero] at hc3; omega
  rcases multiset_exists_max hb_ne with ⟨w, hw, hw_le⟩
  rcases multiset_exists_max hc_ne with ⟨v, hv, hv_le⟩
  have hbe_ne : b.erase w ≠ 0 := fun h0 => by
    have hcard := congrArg Multiset.card (Multiset.cons_erase hw)
    rw [h0, Multiset.card_cons, Multiset.card_zero] at hcard; omega
  have hce_ne : c.erase v ≠ 0 := fun h0 => by
    have hcard := congrArg Multiset.card (Multiset.cons_erase hv)
    rw [h0, Multiset.card_cons, Multiset.card_zero] at hcard; omega
  rcases multiset_exists_max hbe_ne with ⟨wp, hwp, hwp_le⟩
  rcases multiset_exists_max hce_ne with ⟨vp, hvp, hvp_le⟩
  by_cases hcmp : wp ≤ vp
  · exact dispatch_ordered hd9 ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
      hb_nc hc_nc hsp2 hw hw_le hwp hwp_le hv hv_le hvp hvp_le hcmp
  · exact swap_bc (dispatch_ordered hd9 ha hc hb ha3 hc3 hb3 (by omega) hra2 h2a h1c h1b h3a
      hc2 hb2 (Ne.symm hne) hc_nc hb_nc hsp2.symm hv hv_le hvp hvp_le hw hw_le hwp hwp_le (by omega))

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H4_R1
