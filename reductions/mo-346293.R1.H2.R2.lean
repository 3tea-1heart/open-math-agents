import OMAReductions.R_mo_346293_R1
import Mathlib

-- Reduction mo-346293.R1.H2.R2
-- Credit: @TheBeems
-- A compact bound for the holomorphic hull is stable under intersection:
-- intersect the two bounds and restrict the separator from either side.
-- This avoids requiring pairwise convexity in the same coordinates.
namespace OMA.R_mo_346293_R1_H2_R2
open CategoryTheory TopologicalSpace
open scoped Manifold ContDiff

private theorem meet_closed {X : Type} [TopologicalSpace X]
    (P : Opens X → Prop) (pair : ∀ U V, P U → P V → P (U ⊓ V))
    (S : Finset (Opens X)) (hn : S.Nonempty) (hs : ∀ U ∈ S, P U) :
    P (S.inf id) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hn
  | @insert U T _ ih =>
    have hu := hs U (Finset.mem_insert_self _ _)
    by_cases ht : T.Nonempty
    · rw [Finset.inf_insert]
      exact pair U _ hu (ih ht (fun V hv => hs V (Finset.mem_insert_of_mem hv)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      simpa using hu

-- Only individual members need a chart and a compact hull bound.
def H1 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X],
    ∃ C : Set (Opens X), sSup C = ⊤ ∧
      (∀ S : Finset (Opens X), S.Nonempty → (↑S : Set (Opens X)) ⊆ C →
        IsEmpty ↥(S.inf id) ∨ ContractibleSpace ↥(S.inf id)) ∧
      ∀ U ∈ C, (∃ a : X, (U : Set X) ⊆ (chartAt (Fin d → ℂ) a).source) ∧
        ∀ K : Set X, IsCompact K → K ⊆ (U : Set X) →
          ∃ L : Set X, IsCompact L ∧ L ⊆ (U : Set X) ∧
            ∀ x ∈ (U : Set X), x ∉ L →
              ∃ f : X → ℂ, ContMDiffOn (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) ∞ f (U : Set X) ∧
                ∀ y ∈ K, ‖f y‖ < ‖f x‖

-- Additive vanishing for one holomorphically convex chart domain.
def H2 : Prop :=
  ∀ (d : ℕ) (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold (𝓘(ℂ, Fin d → ℂ)) ∞ X],
    ∀ (U : Opens X) (a : X), (U : Set X) ⊆ (chartAt (Fin d → ℂ) a).source →
      (∀ K : Set X, IsCompact K → K ⊆ (U : Set X) →
          ∃ L : Set X, IsCompact L ∧ L ⊆ (U : Set X) ∧
            ∀ x ∈ (U : Set X), x ∉ L →
              ∃ f : X → ℂ, ContMDiffOn (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) ∞ f (U : Set X) ∧
                ∀ y ∈ K, ‖f y‖ < ‖f x‖) →
      ∀ k : ℕ, Subsingleton
        (((presheafToSheaf (Opens.grothendieckTopology (TopCat.of X)) AddCommGrpCat.{0}).obj
          ((smoothSheafCommRing (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) X ℂ).obj ⋙
            (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat.{0}))).H' (k + 1) U)

theorem main : H1 → H2 → OMA.R_mo_346293_R1.H2 := by
  intro geom van d X _ _ _ _ _
  obtain ⟨C, cover, good, members⟩ := geom d X
  refine ⟨C, cover, ?_⟩
  intro S hn hs
  obtain ⟨W, hw⟩ := hn
  obtain ⟨a, ha⟩ := (members W (hs hw)).1
  have sub : S.inf id ≤ W := Finset.inf_le (f := id) hw
  refine ⟨good S ⟨W, hw⟩ hs, van d X (S.inf id) a (fun _ hy => ha (sub hy)) ?_⟩
  let P : Opens X → Prop := fun U =>
    ∀ K : Set X, IsCompact K → K ⊆ (U : Set X) →
          ∃ L : Set X, IsCompact L ∧ L ⊆ (U : Set X) ∧
            ∀ x ∈ (U : Set X), x ∉ L →
              ∃ f : X → ℂ, ContMDiffOn (𝓘(ℂ, Fin d → ℂ)) (𝓘(ℂ, ℂ)) ∞ f (U : Set X) ∧
                ∀ y ∈ K, ‖f y‖ < ‖f x‖
  refine meet_closed P ?_ S ⟨W, hw⟩ (fun U hu => (members U (hs hu)).2)
  intro U V hu hv K hk hsub
  change K ⊆ (U : Set X) ∩ (V : Set X) at hsub
  obtain ⟨A, hA, haU, sepU⟩ := hu K hk (fun _ hy => (hsub hy).1)
  obtain ⟨B, hB, hbV, sepV⟩ := hv K hk (fun _ hy => (hsub hy).2)
  refine ⟨A ∩ B, hA.inter hB, (fun _ hy => ⟨haU hy.1, hbV hy.2⟩), ?_⟩
  intro x hx hxAB
  change x ∈ (U : Set X) ∩ (V : Set X) at hx
  by_cases hxa : x ∈ A
  · obtain ⟨f, hf, hsep⟩ := sepV x hx.2 (fun hxb => hxAB ⟨hxa, hxb⟩)
    exact ⟨f, hf.mono (fun _ hy => hy.2), hsep⟩
  · obtain ⟨f, hf, hsep⟩ := sepU x hx.1 hxa
    exact ⟨f, hf.mono (fun _ hy => hy.1), hsep⟩

end OMA.R_mo_346293_R1_H2_R2
