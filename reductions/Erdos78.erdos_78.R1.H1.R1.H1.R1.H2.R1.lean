import OMAReductions.R_Erdos78_erdos_78_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1

open Filter Finset ComplexityTheory Erdos78

-- On a set of size 2k - 1, the k-subsets have odd total count.
-- Each nonempty face of size below k belongs to evenly many of them.
def H1 : Prop :=
  ∀ (n d : ℕ) (T : Finset (Fin n)) (F : Finset (Finset (Fin n))),
    T.card = 2 * 2 ^ d - 1 →
    (∀ R ∈ F, 0 < R.card ∧ R.card < 2 ^ d) →
    ¬ ∀ S ∈ T.powersetCard (2 ^ d), ((F.filter (· ⊆ S)).card : ZMod 2) = 1

-- This relaxes exclusion at k to consistency of a binary linear system.
-- Each homogeneous k-set gives a row indexed by its nonempty proper faces.
-- The marks need no algorithm. Even many homogeneous sets are allowed.
-- For example, in k disjoint copies of the complete graph on k vertices,
-- mark all singletons of the first component and a fixed pair per component.
-- For even k at least four, all k components and all k^k transversals pass.
def H2 : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∃ b : ℕ × ℕ × ℕ → Bool, IsPolyTime b ∧
    ∀ᶠ j : ℕ in atTop, ∃ d : ℕ, 2 ^ d ≤ C * j ∧
      ∃ F : Finset (Finset (Fin (2 ^ j))),
        (∀ R ∈ F, 0 < R.card ∧ R.card < 2 ^ d) ∧
        let G := SimpleGraph.fromRel (fun u v : Fin (2 ^ j) => b (j, (u : ℕ), (v : ℕ)))
        ∀ S : Finset (Fin (2 ^ j)), G.IsNClique (2 ^ d) S ∨ Gᶜ.IsNClique (2 ^ d) S →
          ((F.filter (· ⊆ S)).card : ZMod 2) = 1

theorem main : H1 → H2 → OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1.H2 := by
  rintro hpar ⟨C, hC, b, hb, hev⟩
  refine ⟨2 * C, by omega, b, hb, ?_⟩
  filter_upwards [hev] with j hj
  obtain ⟨d, hd, F, hF, hmark⟩ := hj
  let G := SimpleGraph.fromRel (fun u v : Fin (2 ^ j) => b (j, (u : ℕ), (v : ℕ)))
  have hle : 2 * 2 ^ d - 1 ≤ 2 * C * j := by rw [mul_assoc]; omega
  have aux : ∀ A : SimpleGraph (Fin (2 ^ j)), A = G ∨ A = Gᶜ → A.CliqueFree (2 * C * j) := by
    intro A hA
    apply SimpleGraph.CliqueFree.mono hle
    intro T hT
    apply hpar _ d T F hT.card_eq hF
    intro S hS
    obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hS
    have hs : A.IsNClique (2 ^ d) S :=
      ⟨hT.isClique.subset (Finset.coe_subset.mpr hsub), hc⟩
    apply hmark S
    rcases hA with e | e <;> rw [e] at hs
    · exact Or.inl hs
    · exact Or.inr hs
  exact ⟨aux G (Or.inl rfl), aux Gᶜ (Or.inr rfl)⟩

end OMA.R_Erdos78_erdos_78_R1_H1_R1_H1_R1_H2_R1
