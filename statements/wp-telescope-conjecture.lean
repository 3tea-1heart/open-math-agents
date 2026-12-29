import Mathlib.Init

namespace OMA.S_wp_telescope_conjecture

def IsReflectiveLocalization {α : Type} (le : α → α → Prop) (L : α → α) (P : α → Prop) : Prop :=
  (∀ x, P (L x)) ∧
  (∀ x, P x → L x = x) ∧
  (∀ x y, le x y → le (L x) (L y)) ∧
  (∀ x, le x (L x)) ∧
  (∀ x y, P y → le x y → le (L x) y)

theorem main :
    ∀ (α : Type) (le : α → α → Prop)
      (hantisymm : ∀ x y, le x y → le y x → x = y)
      (LT LK : α → α) (PT PK : α → Prop),
      IsReflectiveLocalization le LT PT →
      IsReflectiveLocalization le LK PK →
      ((∀ x, LT x = LK x) ↔ (∀ x, PT x ↔ PK x)) ∧
      ((∀ x, PK x → PT x) → (∀ x, LK (LT x) = LK x)) := by
  sorry

end OMA.S_wp_telescope_conjecture
