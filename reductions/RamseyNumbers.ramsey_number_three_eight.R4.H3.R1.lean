import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R4

/-!
Split H3 by F.Adj 0 1 vs ¬ F.Adj 0 1.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R1

open SimpleGraph RamseyNumbers Finset
open scoped Classical

def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)), F.Adj 0 1 → F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) → (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 20)) (A : Fin 20 → Finset (Fin 7)), ¬ F.Adj 0 1 → F.CliqueFree 3 → Fᶜ.CliqueFree 7 →
    (∀ i, 1 ≤ (A i).card) → (∃ i, (A i).card = 1) →
    (∀ i j, F.Adj i j → Disjoint (A i) (A j)) →
    (∀ y, (univ.filter (fun i => y ∈ A i)).card ≤ 6) →
    (∀ i, F.degree i + (A i).card ≤ 7) → F.edgeFinset.card ≤ 49 →
    ∃ I : Finset (Fin 20), Fᶜ.IsClique I ∧ (I.biUnion A).card < I.card

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R4.H3 := by
  intro h1 h2 F A
  by_cases h : F.Adj 0 1
  · exact h1 F A h
  · exact h2 F A (h)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R4_H3_R1
