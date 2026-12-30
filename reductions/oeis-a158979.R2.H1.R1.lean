import OMAReductions.R_oeis_a158979_R2

/-!
Split H1 at f 0 = 300.
-/

namespace OMA.R_oeis_a158979_R2_H1_R1

open Finset
open scoped ArithmeticFunction

def H1 : Prop :=
  ∀ f : ℕ → ℕ, f 0 ≤ 300 → (f = (fun i => (7*i+1)^4 + (7*i+2)^4) ∨
    ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + (7*i + if a % 7 = 0 then 2 else 1)^4)) →
  ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∃ D : ℕ, L ≤ D ∧
    (∑ d ∈ Icc 1 D, (∑ i ∈ range d, if d ∣ f i then (ArithmeticFunction.moebius d : ℝ) * Real.log d else 0) /
      (d : ℝ)) < -c

def H2 : Prop :=
  ∀ f : ℕ → ℕ, 300 < f 0 → (f = (fun i => (7*i+1)^4 + (7*i+2)^4) ∨
    ∃ a : ℕ, 0 < a ∧ f = (fun i => a^4 + (7*i + if a % 7 = 0 then 2 else 1)^4)) →
  ∃ c : ℝ, 0 < c ∧ ∀ L : ℕ, ∃ D : ℕ, L ≤ D ∧
    (∑ d ∈ Icc 1 D, (∑ i ∈ range d, if d ∣ f i then (ArithmeticFunction.moebius d : ℝ) * Real.log d else 0) /
      (d : ℝ)) < -c

theorem main : H1 → H2 → OMA.R_oeis_a158979_R2.H1 := by
  intro h1 h2 f
  by_cases h : f 0 ≤ 300
  · exact h1 f h
  · exact h2 f (Nat.lt_of_not_ge h)

end OMA.R_oeis_a158979_R2_H1_R1
