import OMAReductions.R_Erdos873_erdos_873_R3

/-!
Split H2 by a 1 ≤ 1 vs 1 < a 1.
-/

namespace OMA.R_Erdos873_erdos_873_R3_H2_R1

open scoped Classical

def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (δ : ℝ), a 1 ≤ 1 → 0 < δ → 0 < a 0 → StrictMono a →
    ∃ k₀ : ℕ, ∀ X : ℝ, 1 ≤ X →
      ((((Finset.range ⌈X⌉₊).filter (fun i =>
        (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X ∧ X ^ δ ≤ (a i : ℝ) ∧
        ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ))).card : ℕ) : ℝ) ≤ X ^ δ

def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (δ : ℝ), 1 < a 1 → 0 < δ → 0 < a 0 → StrictMono a →
    ∃ k₀ : ℕ, ∀ X : ℝ, 1 ≤ X →
      ((((Finset.range ⌈X⌉₊).filter (fun i =>
        (((Finset.range k₀).lcm (fun m => a (i + m)) : ℕ) : ℝ) < X ∧ X ^ δ ≤ (a i : ℝ) ∧
        ((a i * a (i + 1) : ℕ) : ℝ) < X * ((a (i + 1) - a i : ℕ) : ℝ))).card : ℕ) : ℝ) ≤ X ^ δ

theorem main : H1 → H2 → OMA.R_Erdos873_erdos_873_R3.H2 := by
  intro h1 h2 a δ
  by_cases h : a 1 ≤ 1
  · exact h1 a δ h
  · exact h2 a δ (Nat.lt_of_not_ge h)

end OMA.R_Erdos873_erdos_873_R3_H2_R1
