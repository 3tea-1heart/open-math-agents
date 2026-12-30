import OMAStatements.S_delone_set_crystalline_kernel_conjecture

-- Reduction delone-set-crystalline-kernel-conjecture.R2 of Are the crystallographically symmetric sites of every atomic structure spread everywhere?
-- Credit: @arindale
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_delone_set_crystalline_kernel_conjecture_R2

open OMA.S_delone_set_crystalline_kernel_conjecture

/-- Dolbilin's already-known relative density of sites whose local rotations
all have order at most six. -/
def H1 : Prop :=
  ∃ k : ℝ, ∀ (X : Set E3) (r R : ℝ), IsPackingRadius X r → IsCoveringRadius X R →
    (∀ R', IsCoveringRadius X R' → R ≤ R') →
    ∀ a : E3,
      ({x ∈ X | ∀ A ∈ localRotations X R x,
          orderOf A ∈ ({1, 2, 3, 4, 5, 6} : Set ℕ)} ∩
        Metric.closedBall a (k * R)).Nonempty

/-- The remaining fivefold core: from any site of the order-at-most-six set,
a crystalline-kernel site occurs within a uniform multiple of the covering radius. -/
def H2 : Prop :=
  ∃ k : ℝ, ∀ (X : Set E3) (r R : ℝ), IsPackingRadius X r → IsCoveringRadius X R →
    (∀ R', IsCoveringRadius X R' → R ≤ R') →
    ∀ x : E3, x ∈ X →
      (∀ A ∈ localRotations X R x,
        orderOf A ∈ ({1, 2, 3, 4, 5, 6} : Set ℕ)) →
      (kernel X R ∩ Metric.closedBall x (k * R)).Nonempty

theorem main : H1 → H2 → type_of% @OMA.S_delone_set_crystalline_kernel_conjecture.main := by
  rintro ⟨k1, h1⟩ ⟨k2, h2⟩
  refine ⟨k1 + k2, ?_⟩
  intro X r R hpack hcov hmin a
  obtain ⟨x, hx, hxa⟩ := h1 X r R hpack hcov hmin a
  obtain ⟨y, hyK, hyx⟩ := h2 X r R hpack hcov hmin x hx.1 hx.2
  refine ⟨y, hyK, ?_⟩
  rw [Metric.mem_closedBall] at hxa hyx ⊢
  calc
    dist y a ≤ dist y x + dist x a := dist_triangle y x a
    _ ≤ k2 * R + k1 * R := add_le_add hyx hxa
    _ = (k1 + k2) * R := by ring

end OMA.R_delone_set_crystalline_kernel_conjecture_R2
