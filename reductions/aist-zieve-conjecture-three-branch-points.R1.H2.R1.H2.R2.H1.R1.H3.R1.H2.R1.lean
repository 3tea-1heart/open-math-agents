import OMAReductions.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1

-- Reduction aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2.R1
-- of step aist-zieve-conjecture-three-branch-points.R1.H2.R1.H2.R2.H1.R1.H3.R1.H2
-- Credit: @pokemonlover1234
--
-- Losslessly splits the genus-1 fixed-point-free q >= 4 branch H3.R1.H2
-- (h = 1, 9 <= d, r(a) = 2, 2 notin a, 3 notin a, 1 notin b, 1 notin c, b != c,
-- 1 <= r3(b), 1 <= r3(c), max(r3(b), r3(c)) >= 2) into four terminal structural leaves:
-- 1. H1 (one-sided C_{2k}, WLOG r3(c) = 1 and r3(b) >= 2 via b <-> c inversion symmetry):
--    one branch has the form (m, 2^k) while the other has at least two parts >= 3.
-- 2. H2 (two-sided, WLOG b constant m^r via b <-> c symmetry):
--    both b and c have at least two parts >= 3, b != c, and all parts of b are equal.
-- 3. H3 (two-sided, both b and c non-constant with spread 1):
--    b is supported on {u, u + 1} (both present) and c on {v, v + 1} (both present).
-- 4. H4 (two-sided, both b and c non-constant with max spread >= 2):
--    both b and c are non-constant and at least one has two parts differing by >= 2.

namespace OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1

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

private lemma multiset_min_max {s : Multiset ℕ} (hs : s ≠ 0) :
    ∃ mn mx, mn ∈ s ∧ mx ∈ s ∧ (∀ x ∈ s, mn ≤ x) ∧ (∀ x ∈ s, x ≤ mx) := by
  induction s using Multiset.induction with
  | empty => exact absurd rfl hs
  | cons a t ih =>
    by_cases ht : t = 0
    · subst ht; exact ⟨a, a, by simp, by simp, fun x hx => by simp at hx; omega, fun x hx => by simp at hx; omega⟩
    · rcases ih ht with ⟨mn, mx, hmn, hmx, hle, hge⟩
      refine ⟨min a mn, max a mx, ?_, ?_, ?_, ?_⟩
      · by_cases h : a ≤ mn
        · rw [min_eq_left h]; exact Multiset.mem_cons_self a t
        · rw [min_eq_right (by omega)]; exact Multiset.mem_cons_of_mem hmn
      · by_cases h : mx ≤ a
        · rw [max_eq_left h]; exact Multiset.mem_cons_self a t
        · rw [max_eq_right (by omega)]; exact Multiset.mem_cons_of_mem hmx
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact min_le_left _ _
        · exact le_trans (min_le_right _ _) (hle x hx')
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact le_trans (hge x hx') (le_max_right _ _)

/-- One-sided `C_{2k}` leaf of `H3.R1.H2` (`q ≥ 4`, `1 ∉ b`, `1 ∉ c`, WLOG `r3(c) = 1` and `r3(b) ≥ 2`). -/
def H1 : Prop :=
  ∀ (d : ℕ), 9 ≤ d → ∀ a b c : Multiset ℕ,
    Branch d a → Branch d b → Branch d c →
    3 ≤ a.card → 3 ≤ b.card → 3 ≤ c.card →
    a.card + b.card + c.card = d →
    (a.filter (2 ≤ ·)).card = 2 → 2 ∉ a →
    1 ∉ b → 1 ∉ c →
    3 ∉ a →
    2 ≤ (b.filter (3 ≤ ·)).card → (c.filter (3 ≤ ·)).card = 1 →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Two-sided leaf of `H3.R1.H2` with at least one constant branch (WLOG `b` constant). -/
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
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Two-sided leaf of `H3.R1.H2` where both `b` and `c` are non-constant of spread `1`. -/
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
    (∃ u : ℕ, (∀ x ∈ b, x = u ∨ x = u + 1) ∧ u ∈ b ∧ u + 1 ∈ b) →
    (∃ v : ℕ, (∀ y ∈ c, y = v ∨ y = v + 1) ∧ v ∈ c ∧ v + 1 ∈ c) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

/-- Two-sided leaf of `H3.R1.H2` where both `b` and `c` are non-constant and `max(spread b, spread c) ≥ 2`. -/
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
    (∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ < x₂) →
    (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ < y₂) →
    ((∃ x₁ ∈ b, ∃ x₂ ∈ b, x₁ + 2 ≤ x₂) ∨ (∃ y₁ ∈ c, ∃ y₂ ∈ c, y₁ + 2 ≤ y₂)) →
    ∃ x y z : Equiv.Perm (Fin d),
      fullCycleType x = a ∧ fullCycleType y = b ∧ fullCycleType z = c ∧
      x * y * z = 1 ∧ Transitive x y z

theorem main :
    H1 → H2 → H3 → H4 →
    OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb1 hc1 hne h2or _ _ _ _
  by_cases hc2 : 2 ≤ (c.filter (3 ≤ ·)).card
  · by_cases hb2 : 2 ≤ (b.filter (3 ≤ ·)).card
    · by_cases hbcst : ∃ m : ℕ, ∀ x ∈ b, x = m
      · exact h2 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne hbcst
      · by_cases hccst : ∃ m : ℕ, ∀ y ∈ c, y = m
        · exact swap_bc (h2 d hd9 a c b ha hc hb ha3 hc3 hb3 (by omega) hra2 h2a h1c h1b h3a hc2 hb2
            (Ne.symm hne) hccst)
        · have hb_ne : b ≠ 0 := fun h => by rw [h, Multiset.card_zero] at hb3; omega
          have hc_ne : c ≠ 0 := fun h => by rw [h, Multiset.card_zero] at hc3; omega
          rcases multiset_min_max hb_ne with ⟨mb, Mb, hmb, hMb, hble, hbge⟩
          rcases multiset_min_max hc_ne with ⟨mc, Mc, hmc, hMc, hcle, hcge⟩
          have hblt : mb < Mb := by
            by_contra hge
            exact hbcst ⟨mb, fun x hx => by have := hble x hx; have := hbge x hx; omega⟩
          have hclt : mc < Mc := by
            by_contra hge
            exact hccst ⟨mc, fun y hy => by have := hcle y hy; have := hcge y hy; omega⟩
          by_cases hsp2 : mb + 2 ≤ Mb ∨ mc + 2 ≤ Mc
          · exact h4 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
              ⟨mb, hmb, Mb, hMb, hblt⟩ ⟨mc, hmc, Mc, hMc, hclt⟩
              (hsp2.imp (fun h => ⟨mb, hmb, Mb, hMb, h⟩) (fun h => ⟨mc, hmc, Mc, hMc, h⟩))
          · have hMb_eq : Mb = mb + 1 := by omega
            have hMc_eq : Mc = mc + 1 := by omega
            exact h3 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc2 hne
              ⟨mb, fun x hx => by have := hble x hx; have := hbge x hx; omega, hmb, hMb_eq ▸ hMb⟩
              ⟨mc, fun y hy => by have := hcle y hy; have := hcge y hy; omega, hmc, hMc_eq ▸ hMc⟩
    · have hb_eq1 : (b.filter (3 ≤ ·)).card = 1 := by omega
      exact swap_bc (h1 d hd9 a c b ha hc hb ha3 hc3 hb3 (by omega) hra2 h2a h1c h1b h3a hc2 hb_eq1)
  · have hc_eq1 : (c.filter (3 ≤ ·)).card = 1 := by omega
    have hb2 : 2 ≤ (b.filter (3 ≤ ·)).card := by
      rcases h2or with h | h
      · exact h
      · omega
    exact h1 d hd9 a b c ha hb hc ha3 hb3 hc3 hrh hra2 h2a h1b h1c h3a hb2 hc_eq1

end OMA.R_aist_zieve_conjecture_three_branch_points_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
