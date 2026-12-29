import OMAReductions.R_mo_245543_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_245543_R1_H2_R1_H2_R1

open OMA.S_mo_245543

def H1 : Prop :=
  ∀ (n r p : ℕ), n ≤ 300 → 2 ≤ p → p ≤ min n r →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      (A : Atlas n X), ComplexAtlas A → (∃ H : Frames 1 X, Ample A H) →
      ∀ G : Frames r X, Ample A G →
      PositiveRepresentative A G p

def H2 : Prop :=
  ∀ (n r p : ℕ), 300 < n → 2 ≤ p → p ≤ min n r →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
      (A : Atlas n X), ComplexAtlas A → (∃ H : Frames 1 X, Ample A H) →
      ∀ G : Frames r X, Ample A G →
      PositiveRepresentative A G p

theorem main : H1 → H2 → OMA.R_mo_245543_R1_H2_R1.H2 := by
  intro h1 h2 n r p
  by_cases h : n ≤ 300
  · exact h1 n r p h
  · exact h2 n r p (Nat.lt_of_not_ge h)

end OMA.R_mo_245543_R1_H2_R1_H2_R1
