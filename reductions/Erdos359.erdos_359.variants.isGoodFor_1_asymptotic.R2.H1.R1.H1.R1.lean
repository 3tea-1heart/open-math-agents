import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1

/-!
Split H1 at A 0 = 300.
-/

namespace OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1_H1_R1

open Filter Asymptotics Finset

def H1 : Prop :=
  ∀ A : ℕ → ℕ, A 0 ≤ 300 → Erdos359.IsGoodFor A 1 →
    (fun k => (A k : ℝ)) =o[atTop] (fun k : ℕ => (k+1 : ℝ)*Real.log k)

def H2 : Prop :=
  ∀ A : ℕ → ℕ, 300 < A 0 → Erdos359.IsGoodFor A 1 →
    (fun k => (A k : ℝ)) =o[atTop] (fun k : ℕ => (k+1 : ℝ)*Real.log k)

theorem main : H1 → H2 → OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1.H1 := by
  intro h1 h2 A
  by_cases h : A 0 ≤ 300
  · exact h1 A h
  · exact h2 A (Nat.lt_of_not_ge h)

end OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R2_H1_R1_H1_R1
