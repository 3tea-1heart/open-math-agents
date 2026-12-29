import OMAReductions.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1

open OMA.S_opg_unsolvability_of_word_problem_for_2_knot_complements

def H1 : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E]
    (p q : E → V) (w : E → List (V × Bool)) (r : V),
    Fintype.card V = Fintype.card E + 1 → (∀ v, Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) r v) →
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E')
      (p' q' : E' → V') (w' : E' → List (V' × Bool)) (r' : V'),
      Fintype.card V' = Fintype.card E' + 1 ∧ (∀ v, Relation.EqvGen (fun x y => ∃ i, p' i = x ∧ q' i = y) r' v) ∧
      (∀ i, (w' i).length ≤ 1) ∧
      ∃ f : PresentedGroup (Set.range (fun i => FreeGroup.of (p i) * FreeGroup.mk (w i) *
        (FreeGroup.mk (w i) * FreeGroup.of (q i))⁻¹)) →* PresentedGroup (Set.range (fun i => FreeGroup.of (p' i) * FreeGroup.mk (w' i) *
          (FreeGroup.mk (w' i) * FreeGroup.of (q' i))⁻¹)),
        Function.Injective f


/-- Each tube label is empty or a single signed generator. The realization
only needs tubes that pass through at most one base disk. Edge subdivision
handles all longer words in H1. -/
def H2 : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E]
    (p q : E → V) (w : E → List (V × Bool)) (r : V),
    Fintype.card V = Fintype.card E + 1 → (∀ v, Relation.EqvGen (fun x y => ∃ i, p i = x ∧ q i = y) r v) →
    (∀ i, (w i).length ≤ 1) →
    ∃ (e : S2 → E4) (x : ↥(Set.range e)ᶜ), IsSmoothEmbedding e ∧
      ∃ h : PresentedGroup (Set.range (fun i => FreeGroup.of (p i) * FreeGroup.mk (w i) *
        (FreeGroup.mk (w i) * FreeGroup.of (q i))⁻¹)) →*
        FundamentalGroup (↥(Set.range e)ᶜ) x, Function.Injective h

theorem main : H1 → H2 → OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1.H2 := by
  intro hnorm hgeom m _ p q w hconn _
  obtain ⟨V, E, _, _, p', q', w', r, hcard, hconn', hlen, f, hf⟩ :=
    hnorm p q (fun i => (w i).toWord) 0 (by simp) hconn
  obtain ⟨e, x, he, g, hg⟩ := hgeom p' q' w' r hcard hconn' hlen
  refine ⟨e, x, he, ?_⟩
  have hrel : Set.range (fun i => FreeGroup.of (p i) * FreeGroup.mk ((w i).toWord) *
        (FreeGroup.mk ((w i).toWord) * FreeGroup.of (q i))⁻¹) =
      Set.range (fun i => FreeGroup.of (p i) * w i * (w i * FreeGroup.of (q i))⁻¹) := by
    simp only [FreeGroup.mk_toWord]
  change ∃ h : PresentedGroup (Set.range (fun i =>
    FreeGroup.of (p i) * w i * (w i * FreeGroup.of (q i))⁻¹)) →*
      FundamentalGroup (↥(Set.range e)ᶜ) x, Function.Injective h
  rw [← hrel]
  exact ⟨g.comp f, hg.comp hf⟩

end OMA.R_opg_unsolvability_of_word_problem_for_2_knot_complements_R1_H2_R1_H2_R1
