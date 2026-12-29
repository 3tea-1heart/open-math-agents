import Mathlib.Init

/-!
# English version of Manin's "Correspondences, motifs and monoidal transformations"

Source: https://mathoverflow.net/questions/100562

Partial formalization of the category of set-theoretic correspondences (binary
relations `R : A → B → Prop`): relational composition is associative, and the
equality relation acts as left and right identity.
-/

namespace OMA.S_mo_100562

def RelComp {A B C : Type} (R : A → B → Prop) (S : B → C → Prop) : A → C → Prop :=
  fun a c => ∃ b, R a b ∧ S b c

theorem main :
    (∀ (A B C D : Type) (R : A → B → Prop) (S : B → C → Prop) (T : C → D → Prop) a d,
      RelComp (RelComp R S) T a d ↔ RelComp R (RelComp S T) a d) ∧
    (∀ (A B : Type) (R : A → B → Prop) a b,
      RelComp Eq R a b ↔ R a b) ∧
    (∀ (A B : Type) (R : A → B → Prop) a b,
      RelComp R Eq a b ↔ R a b) := by
  sorry

end OMA.S_mo_100562
