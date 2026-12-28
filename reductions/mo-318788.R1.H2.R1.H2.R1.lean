import OMAReductions.R_mo_318788_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_mo_318788_R1_H2_R1_H2_R1

open OMA.S_mo_318788

def H1 : Prop :=
  ∀ {n m l : ℕ}, n ≤ 300 → ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X n m) (g : Charts Y n l),
    3 ≤ n → ComplexAtlas e → ComplexAtlas g →
    (∃ w, Kahler e w) → (∃ w, Kahler g w) →
    TorsionCanonical e → TorsionCanonical g → Bimeromorphic e g →
    ∀ k : ℕ, betti X k = betti Y k

def H2 : Prop :=
  ∀ {n m l : ℕ}, 300 < n → ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y]
    (e : Charts X n m) (g : Charts Y n l),
    3 ≤ n → ComplexAtlas e → ComplexAtlas g →
    (∃ w, Kahler e w) → (∃ w, Kahler g w) →
    TorsionCanonical e → TorsionCanonical g → Bimeromorphic e g →
    ∀ k : ℕ, betti X k = betti Y k

theorem main : H1 → H2 → OMA.R_mo_318788_R1_H2_R1.H2 := by
  intro h1 h2 n m l
  by_cases h : n ≤ 300
  · exact h1 h
  · exact h2 (Nat.lt_of_not_ge h)

end OMA.R_mo_318788_R1_H2_R1_H2_R1
