import OMAStatements.S_wp_frankl_conjecture

/-!
# Frankl conjecture: reduction via distributive lattices (intersection-closed families)

Unconditionally discharges union-closed families with nonempty total intersection
(a common element belongs to every member, hence to at least half of all members),
then splits the remaining families along intersection-closure:
* `H1`: distributive-lattice regime (families closed under both union and intersection,
  settled by Poonen 1992 / Abe 2000 via minimal nonempty members);
* `H2`: non-distributive open core (union-closed families not closed under intersection).
-/

namespace OMA.R_wp_frankl_conjecture_R4

private lemma abundant_of_common_mem {α : Type} (F : Finset (Set α)) (a : α)
    (ha : ∀ A ∈ F, a ∈ A) :
    F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card := by
  have hfilt : @Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F = F := by
    ext A
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    exact ha A
  rw [hfilt]
  omega

/-- Finite distributive-lattice regime: families closed under both union and intersection,
containing a nonempty member, with empty total intersection. -/
def H1 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (¬ ∃ a : α, ∀ A ∈ F, a ∈ A) →
    (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) →
    ∃ a : α, F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card

/-- Non-distributive open core: union-closed families with a nonempty member and empty
total intersection that fail to be closed under intersection. -/
def H2 : Prop :=
  ∀ (α : Type) (F : Finset (Set α)),
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (¬ ∃ a : α, ∀ A ∈ F, a ∈ A) →
    (¬ ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) →
    ∃ a : α, F.card ≤ 2 * (@Finset.filter _ (fun A => a ∈ A) (fun _ => Classical.propDecidable _) F).card

theorem main : H1 → H2 → type_of% @OMA.S_wp_frankl_conjecture.main := by
  intro h1 h2 α F hU hne
  by_cases hcomm : ∃ a : α, ∀ A ∈ F, a ∈ A
  · obtain ⟨a, ha⟩ := hcomm
    exact ⟨a, abundant_of_common_mem F a ha⟩
  · by_cases hI : ∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F
    · exact h1 α F hU hne hcomm hI
    · exact h2 α F hU hne hcomm hI

end OMA.R_wp_frankl_conjecture_R4
