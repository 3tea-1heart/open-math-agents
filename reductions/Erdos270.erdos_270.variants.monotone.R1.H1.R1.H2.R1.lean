import OMAReductions.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1

/-!
Split H2 at f 0 = 300.
-/

namespace OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1_H2_R1

open Finset Filter

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → Monotone f → Tendsto f atTop atTop →
    (∀ᶠ n in atTop, f n + 2 ≤ n) → Irrational (Erdos270.series f)

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → Monotone f → Tendsto f atTop atTop →
    (∀ᶠ n in atTop, f n + 2 ≤ n) → Irrational (Erdos270.series f)

theorem main : H1 → H2 → OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1.H2 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_Erdos270_erdos_270_variants_monotone_R1_H1_R1_H2_R1
