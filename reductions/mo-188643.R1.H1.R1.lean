import OMAReductions.R_mo_188643_R1

/-!
# Trivial-Group Reduction to Nontrivial Finite `2`-Groups in mo-188643.R1.H1

Every subsingleton group `Q` is a surjective image of `⊤ : Subgroup (∀ j : Fin 0, P j)` (`m = 0`)
for every rank bound `k : ℕ`, reducing `mo-188643.R1.H1` strictly to `Nontrivial Q`.
-/

namespace OMA.R_mo_188643_R1_H1_R1

/-- Unconditional `0`-factor product section for subsingleton `2`-groups at arbitrary `k : ℕ`. -/
def H1 : Prop :=
  ∀ (k : ℕ) (Q : Type) [Group Q], Subsingleton Q →
    ∃ (m : ℕ) (P : Fin m → Type) (_groups : ∀ j, Group (P j)),
      ∃ _ : ∀ j, Finite (P j),
      (∀ j, IsPGroup 2 (P j) ∧ ∀ K : Subgroup (P j),
        ∃ s : Finset K, s.card ≤ k ∧ Subgroup.closure (s : Set K) = ⊤) ∧
      ∃ (L : Subgroup (∀ j, P j)) (q : L →* Q), Function.Surjective q

/-- Bounded-rank finite `2`-group product section theorem restricted to `Nontrivial Q`. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ (Q : Type) [Group Q] [Finite Q], Nontrivial Q → IsPGroup 2 Q →
    ∃ (m : ℕ) (P : Fin m → Type) (_groups : ∀ j, Group (P j)),
      ∃ _ : ∀ j, Finite (P j),
      (∀ j, IsPGroup 2 (P j) ∧ ∀ K : Subgroup (P j),
        ∃ s : Finset K, s.card ≤ k ∧ Subgroup.closure (s : Set K) = ⊤) ∧
      ∃ (L : Subgroup (∀ j, P j)) (q : L →* Q), Function.Surjective q

theorem main : H1 → H2 → OMA.R_mo_188643_R1.H1 := by
  rintro h1 ⟨k, h2⟩
  refine ⟨k, fun Q _ _ hQ => ?_⟩
  by_cases hnt : Nontrivial Q
  · exact h2 Q hnt hQ
  · exact h1 k Q (not_nontrivial_iff_subsingleton.mp hnt)

end OMA.R_mo_188643_R1_H1_R1
