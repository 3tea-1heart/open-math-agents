import OMAStatements.S_mo_19974

-- Reduction mo-19974.R1 of Minimal volume of 4-manifolds
-- Credit: @adavidzh

namespace OMA.R_mo_19974_R1

open OMA.S_mo_19974

/-- Even large orders `k`. -/
def H1 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → k % 2 = 0 → ∀ X Y : Set Ambient,
    standardModel k X → closedFour Y → Nonempty (Y ≃ₜ X) →
    zeroMinimalVolume Y → diffeomorphic Y X

/-- Odd large orders `k`. -/
def H2 : Prop :=
  ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → k % 2 ≠ 0 → ∀ X Y : Set Ambient,
    standardModel k X → closedFour Y → Nonempty (Y ≃ₜ X) →
    zeroMinimalVolume Y → diffeomorphic Y X

theorem main : H1 → H2 → type_of% @OMA.S_mo_19974.main := by
  intro h1 h2
  rcases h1 with ⟨k1, h1⟩
  rcases h2 with ⟨k2, h2⟩
  refine ⟨max k1 k2, ?_⟩
  intro k hk X Y hs hc he hz
  by_cases hp : k % 2 = 0
  · exact h1 k (le_trans (le_max_left k1 k2) hk) hp X Y hs hc he hz
  · exact h2 k (le_trans (le_max_right k1 k2) hk) hp X Y hs hc he hz

end OMA.R_mo_19974_R1
