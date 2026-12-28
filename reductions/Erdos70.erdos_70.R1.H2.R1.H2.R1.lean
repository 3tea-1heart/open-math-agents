import OMAReductions.R_Erdos70_erdos_70_R1_H2_R1

namespace OMA.R_Erdos70_erdos_70_R1_H2_R1_H2_R1

open Set Ordinal Cardinal

/-- Blue-clique stepping statement for even `k`. -/
def H1 : Prop :=
  ∀ (β : Ordinal.{0}) (k : ℕ), β.card ≤ ℵ₀ → 3 ≤ k → Even k →
    ∀ (r : ℝ → ℝ → ℝ → Prop),
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
        (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y)) →
      (¬ ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise r) →
      (∀ f : ℝ ↪o ℝ, ∃ s : Set ℝ, s ⊆ Set.range f ∧ Cardinal.mk s = k ∧
        s.Triplewise (fun x y z => ¬ r x y z)) →
      ∃ s : Set ℝ, Cardinal.mk s = ↑(k + 1) ∧ s.Triplewise (fun x y z => ¬ r x y z)

/-- Blue-clique stepping statement for odd `k`. -/
def H2 : Prop :=
  ∀ (β : Ordinal.{0}) (k : ℕ), β.card ≤ ℵ₀ → 3 ≤ k → Odd k →
    ∀ (r : ℝ → ℝ → ℝ → Prop),
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
        (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y)) →
      (¬ ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise r) →
      (∀ f : ℝ ↪o ℝ, ∃ s : Set ℝ, s ⊆ Set.range f ∧ Cardinal.mk s = k ∧
        s.Triplewise (fun x y z => ¬ r x y z)) →
      ∃ s : Set ℝ, Cardinal.mk s = ↑(k + 1) ∧ s.Triplewise (fun x y z => ¬ r x y z)

theorem main : H1 → H2 → OMA.R_Erdos70_erdos_70_R1_H2_R1.H2 := by
  intro h1 h2 β k hβ hk r hsym hno hf
  rcases Nat.even_or_odd k with he | ho
  · exact h1 β k hβ hk he r hsym hno hf
  · exact h2 β k hβ hk ho r hsym hno hf

end OMA.R_Erdos70_erdos_70_R1_H2_R1_H2_R1
