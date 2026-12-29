import OMAReductions.R_mo_318788_R1_H2_R1

/-!
Split H1 at m = 300.
-/

namespace OMA.R_mo_318788_R1_H2_R1_H1_R1

open OMA.S_mo_318788

def H1 : Prop :=
  ∀ {m l : ℕ}, m ≤ 300 → ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X 2 m) (g : Charts Y 2 l),
    ComplexAtlas e → ComplexAtlas g →
    (∃ w, Kahler e w) → (∃ w, Kahler g w) →
    TorsionCanonical e → TorsionCanonical g → Bimeromorphic e g →
    ∀ k : ℕ, betti X k = betti Y k

def H2 : Prop :=
  ∀ {m l : ℕ}, 300 < m → ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X 2 m) (g : Charts Y 2 l),
    ComplexAtlas e → ComplexAtlas g →
    (∃ w, Kahler e w) → (∃ w, Kahler g w) →
    TorsionCanonical e → TorsionCanonical g → Bimeromorphic e g →
    ∀ k : ℕ, betti X k = betti Y k

theorem main : H1 → H2 → OMA.R_mo_318788_R1_H2_R1.H1 := by
  intro h1 h2 m l
  by_cases h : m ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_mo_318788_R1_H2_R1_H1_R1
