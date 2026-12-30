import OMAReductions.R_mo_491174_R2

/-!
Split H2 by f 0 = 0 vs f 0 ≠ 0.
-/

namespace OMA.R_mo_491174_R2_H2_R1

open Filter Finset
open scoped Topology

def H1 : Prop :=
  ∀ (f : ℕ → ℤ), f 0 = 0 → (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ z : ℤ, ∃ m : ℕ, 0 < m ∧ f m = z) →
    ∀ n : ℕ,
      (2 < n ∨ (n = 2 ∧ ¬ ((f 2 : ZMod 2) = 1 ∧
        (∀ m : ℕ, m % 2 = 1 → (f m : ZMod 2) = 0)))) →
      ∀ r : ZMod n,
        Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun j =>
          ((∑ i ∈ Icc 1 j, f i : ℤ) : ZMod n) = r)).card : ℝ) / N)
          atTop (𝓝 (1 / (n : ℝ)))

def H2 : Prop :=
  ∀ (f : ℕ → ℤ), f 0 ≠ 0 → (∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) →
    (∀ z : ℤ, ∃ m : ℕ, 0 < m ∧ f m = z) →
    ∀ n : ℕ,
      (2 < n ∨ (n = 2 ∧ ¬ ((f 2 : ZMod 2) = 1 ∧
        (∀ m : ℕ, m % 2 = 1 → (f m : ZMod 2) = 0)))) →
      ∀ r : ZMod n,
        Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun j =>
          ((∑ i ∈ Icc 1 j, f i : ℤ) : ZMod n) = r)).card : ℝ) / N)
          atTop (𝓝 (1 / (n : ℝ)))

theorem main : H1 → H2 → OMA.R_mo_491174_R2.H2 := by
  intro h1 h2 f
  by_cases h : f 0 = 0
  · exact h1 f h
  · exact h2 f (h)

end OMA.R_mo_491174_R2_H2_R1
