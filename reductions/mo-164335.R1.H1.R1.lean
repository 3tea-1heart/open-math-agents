import OMAReductions.R_mo_164335_R1

/-!
# Reduction of mo-164335.R1.H1 to injective non-identity `(n + 1)`-tuples

If `s : Fin (n + 1) → G` generates `G` while no `n`-tuple generates `G`, then `s` cannot repeat
any generator and cannot send any index to `1`.
-/

namespace OMA.R_mo_164335_R1_H1_R1

open CategoryTheory

/-- Minimal `(n + 1)`-element generating tuples are injective and avoid the identity element. -/
def H1 : Prop :=
  ∀ {n : ℕ} {G : Type} [Group G] (s : Fin (n + 1) → G),
    Subgroup.closure (Set.range s) = ⊤ →
    (¬ ∃ t : Fin n → G, Subgroup.closure (Set.range t) = ⊤) →
    Function.Injective s ∧ ∀ i : Fin (n + 1), s i ≠ 1

/-- Free quotient of rank `n` for injective non-identity `(n + 1)`-generator residually finite groups. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (G : Type) [Group G], Group.ResiduallyFinite G →
    ∀ s : Fin (n + 1) → G,
      Subgroup.closure (Set.range s) = ⊤ →
      Function.Injective s →
      (∀ i : Fin (n + 1), s i ≠ 1) →
      (¬ ∃ t : Fin n → G, Subgroup.closure (Set.range t) = ⊤) →
      Nonempty (ProfiniteGrp.profiniteCompletion.obj (GrpCat.of G) ≅
        ProfiniteGrp.profiniteCompletion.obj (GrpCat.of (FreeGroup (Fin n)))) →
      ∃ f : G →* FreeGroup (Fin n), Function.Surjective f

theorem main : H1 → H2 → OMA.R_mo_164335_R1.H1 := by
  intro h1 h2 n hn G _ hrf ⟨s, hs⟩ hnot hiso
  obtain ⟨hinj, hne1⟩ := h1 s hs hnot
  exact h2 n hn G hrf s hs hinj hne1 hnot hiso

end OMA.R_mo_164335_R1_H1_R1
