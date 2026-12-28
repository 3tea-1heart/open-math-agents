import OMAReductions.R_every_real_k_below_random_R1_H3_R1_H2_R1

/-!
# Reduction of the J branch of H2: split random compatibility.

The target is `H2` of `R1.H3.R1.H2.R1`: a non-random sequence `x` with
unbounded excess that satisfies `J(x)` (incompatible with some real) has a
random K-upper bound.

`H1` handles the case where `x` is compatible with some random real `w`.
By Wang, Proposition 3.2(b), a common K-upper bound `u` of `x` and `w` is
random (a K-upper bound of a random sequence is random), so `u` is the needed
random upper bound.

`H2` is the remaining counterexample branch: if `x` is incompatible with every
random real, then `x` has a random K-upper bound.  Its conclusion contradicts
the hypothesis, so `H2` is equivalent to the assertion that no such
counterexample exists in the class (Wang, Proposition 3.2(b)).
-/

namespace OMA.R_every_real_k_below_random_R1_H3_R1_H2_R1_H2_R1
open OMA.S_every_real_k_below_random

/-- If a non-random sequence with unbounded excess is compatible with some
random real, it has a random K-upper bound. -/
def H1 : Prop :=
  ∀ U : List Bool →. List Bool, IsOptimal U →
    ∀ x : ℕ → Bool,
      (∀ C : ℕ, ∃ n : ℕ, (n : ℕ∞) + (C : ℕ∞) < K U (initSeg x n)) →
      (¬ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg x n) + (c : ℕ∞)) →
      (∃ z : ℕ → Bool,
        ¬ ∃ u : ℕ → Bool,
          (∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
            (∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg z n) ≤ K U (initSeg u n) + (d : ℕ∞))) →
      (∃ w : ℕ → Bool,
        (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg w n) + (c : ℕ∞)) ∧
          ∃ u : ℕ → Bool,
            (∃ d : ℕ, ∀ n : ℕ,
                K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
              (∃ d : ℕ, ∀ n : ℕ,
                K U (initSeg w n) ≤ K U (initSeg u n) + (d : ℕ∞))) →
        ∃ y : ℕ → Bool,
          (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)) ∧
            ∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg y n) + (d : ℕ∞)

/-- Counterexample branch: a non-random sequence with unbounded excess that is
incompatible with every random real would still have a random K-upper bound. -/
def H2 : Prop :=
  ∀ U : List Bool →. List Bool, IsOptimal U →
    ∀ x : ℕ → Bool,
      (∀ C : ℕ, ∃ n : ℕ, (n : ℕ∞) + (C : ℕ∞) < K U (initSeg x n)) →
      (¬ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg x n) + (c : ℕ∞)) →
      (∃ z : ℕ → Bool,
        ¬ ∃ u : ℕ → Bool,
          (∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
            (∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg z n) ≤ K U (initSeg u n) + (d : ℕ∞))) →
      (∀ w : ℕ → Bool,
        (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg w n) + (c : ℕ∞)) →
          ¬ ∃ u : ℕ → Bool,
            (∃ d : ℕ, ∀ n : ℕ,
                K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
              (∃ d : ℕ, ∀ n : ℕ,
                K U (initSeg w n) ≤ K U (initSeg u n) + (d : ℕ∞))) →
        ∃ y : ℕ → Bool,
          (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)) ∧
            ∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg y n) + (d : ℕ∞)

theorem main : H1 → H2 → OMA.R_every_real_k_below_random_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 U hU x hxunb hxnon hJ
  by_cases hc : ∃ w : ℕ → Bool,
      (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg w n) + (c : ℕ∞)) ∧
        ∃ u : ℕ → Bool,
          (∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
            (∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg w n) ≤ K U (initSeg u n) + (d : ℕ∞))
  · exact h1 U hU x hxunb hxnon hJ hc
  · have hnc : ∀ w : ℕ → Bool,
        (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg w n) + (c : ℕ∞)) →
          ¬ ∃ u : ℕ → Bool,
            (∃ d : ℕ, ∀ n : ℕ,
                K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
              (∃ d : ℕ, ∀ n : ℕ,
                K U (initSeg w n) ≤ K U (initSeg u n) + (d : ℕ∞)) := by
      intro w hw hcw
      exact hc ⟨w, hw, hcw⟩
    exact h2 U hU x hxunb hxnon hJ hnc

end OMA.R_every_real_k_below_random_R1_H3_R1_H2_R1_H2_R1
