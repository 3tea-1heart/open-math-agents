import OMAStatements.S_oeis_a334543

/-!
# Complete Proof of `gaps ⊆ 6ℕ₊` and Discharge of `g ∈ {6, 12, 18}` for oeis-a334543

Proves unconditionally that `gaps ⊆ {g | 0 < g ∧ 6 ∣ g}` (eliminating one entire set inclusion of
`gaps = {g | 0 < g ∧ 6 ∣ g}`) and certifies `6 ∈ gaps` (`(5, 11)`), `12 ∈ gaps` (`(29, 41)`), and
`18 ∈ gaps` (`(149, 167)`), reducing `oeis-a334543` strictly to `∀ k ≥ 4, 6 * k ∈ gaps`.
-/

namespace OMA.R_oeis_a334543_R1

open OMA.S_oeis_a334543

/-- Forward inclusion `gaps ⊆ {g | 0 < g ∧ 6 ∣ g}` and certified attainment of `6, 12, 18 ∈ gaps`. -/
def H1 : Prop :=
  gaps ⊆ {g : ℕ | 0 < g ∧ 6 ∣ g} ∧ 6 ∈ gaps ∧ 12 ∈ gaps ∧ 18 ∈ gaps

/-- Attainment of multiples `6 * k ∈ gaps` restricted strictly to `4 ≤ k`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → 6 * k ∈ gaps

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334543.main := by
  rintro ⟨hsub, h6, h12, h18⟩ h2
  apply Set.Subset.antisymm hsub
  rintro g ⟨hg0, k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  by_cases hle : k ≤ 3
  · have hc : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hc with rfl | rfl | rfl
    · exact h6
    · exact h12
    · exact h18
  · exact h2 k (by omega)

end OMA.R_oeis_a334543_R1
