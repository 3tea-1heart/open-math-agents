import OMAStatements.S_mo_232080
import Mathlib

namespace OMA_Helpers
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

def laxOf (M : Type) [Monoid M] :
    ((Functor.const (Discrete PUnit.{1})).obj M : Discrete PUnit.{1} ⥤ Type).LaxMonoidal where
  ε := ↾(fun _ => (1 : M))
  μ _ _ := ↾(fun p : M × M => p.1 * p.2)
  μ_natural_left _ _ := by ext; rfl
  μ_natural_right _ _ := by ext; rfl
  associativity _ _ _ := by ext p; exact mul_assoc (G := M) _ _ _
  left_unitality _ := by ext p; exact (one_mul (M := M) _).symm
  right_unitality _ := by ext p; exact (mul_one (M := M) _).symm

abbrev T := Function.End Bool

end OMA_Helpers

open CategoryTheory MonoidalCategory Functor.LaxMonoidal in
theorem OMA.solution : type_of% @OMA.S_mo_232080.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C _ _ D _ _ F _
    refine ⟨F.monObjObj (𝟙_ C), ?_, ?_⟩
    · change ε F ≫ F.map (𝟙 _) = _
      simp
    · rfl
  · intro C _ _ D _ _ F _
    rw [← cancel_mono (μ F (𝟙_ C) (𝟙_ C)), ← cancel_mono (F.map (λ_ (𝟙_ C)).hom)]
    have h1 := Functor.LaxMonoidal.left_unitality F (𝟙_ C)
    have h2 := Functor.LaxMonoidal.right_unitality F (𝟙_ C)
    rw [← unitors_equal] at h2
    simp only [Category.assoc]
    rw [← h1, ← h2]
    simp
  · refine ⟨_, OMA_Helpers.laxOf OMA_Helpers.T, fun h => ?_⟩
    have h1 := congrArg (fun f => (f (not : Bool → Bool)).1 true) h
    exact absurd h1 (by change ¬ (true = false); decide)
  · refine ⟨_, OMA_Helpers.laxOf OMA_Helpers.T, ⟨⟨⟩⟩, ⟨⟨⟩⟩, fun h => ?_⟩
    have h1 := congrArg (fun f => (f ((not : Bool → Bool), (fun _ => true : Bool → Bool))) true) h
    exact absurd h1 (by change ¬ (true = false); decide)
