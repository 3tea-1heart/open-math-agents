import OMAReductions.R_opg_unions_of_triangle_free_graphs_R1

/-!
# Split of `opg-unions-of-triangle-free-graphs.R1.H2` (`𝔠 ≠ ℵ_1`) by Regularity of the Continuum

Proves unconditionally that `𝔠 ≠ ℵ_1` forces `ℵ_1 < 𝔠` (using `Cardinal.aleph_one_le_continuum`),
and splits the Erdős-Hajnal non-CH case into:
- `H1`: `𝔠` is a regular uncountable cardinal strictly greater than `ℵ_1` (e.g., `𝔠 = ℵ_2`),
- `H2`: `𝔠` is a singular cardinal strictly greater than `ℵ_1` (e.g., `𝔠 = ℵ_{ω_1}`).
-/

namespace OMA.R_opg_unions_of_triangle_free_graphs_R1_H2_R2

/-- Erdős-Hajnal `K_4`-free graph not countable union of triangle-free graphs when `ℵ_1 < 𝔠` is regular. -/
def H1 : Prop :=
  Cardinal.aleph.{0} 1 < Cardinal.continuum.{0} →
  (Cardinal.continuum.{0}).IsRegular →
  ∃ (V : Type) (G : SimpleGraph V),
    Uncountable V ∧ G.CliqueFree 4 ∧
      ¬ ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n

/-- Erdős-Hajnal `K_4`-free graph not countable union of triangle-free graphs when `ℵ_1 < 𝔠` is singular. -/
def H2 : Prop :=
  Cardinal.aleph.{0} 1 < Cardinal.continuum.{0} →
  ¬ (Cardinal.continuum.{0}).IsRegular →
  ∃ (V : Type) (G : SimpleGraph V),
    Uncountable V ∧ G.CliqueFree 4 ∧
      ¬ ∃ H : ℕ → SimpleGraph V, (∀ n, (H n).CliqueFree 3) ∧ G = ⨆ n, H n

theorem main : H1 → H2 → OMA.R_opg_unions_of_triangle_free_graphs_R1.H2 := by
  intro h1 h2 hne
  have hgt : Cardinal.aleph.{0} 1 < Cardinal.continuum.{0} :=
    lt_of_le_of_ne Cardinal.aleph_one_le_continuum hne.symm
  by_cases hreg : (Cardinal.continuum.{0}).IsRegular
  · exact h1 hgt hreg
  · exact h2 hgt hreg

end OMA.R_opg_unions_of_triangle_free_graphs_R1_H2_R2
