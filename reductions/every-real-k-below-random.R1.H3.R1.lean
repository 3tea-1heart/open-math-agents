import OMAReductions.R_every_real_k_below_random_R1

/-!
# Reduction of H3: remove the random sequences.

Hypothesis H3 concerns sequences `x` whose excess `K U (x|n) - n` is unbounded.
If `x` is itself random, then `x` witnesses both the random lower bound and the
K-upper bound for itself, with `d = 0`.  Thus the only remaining case is a
non-random sequence `x` with unbounded excess.  This is exactly the case left
open by Wang's incompatibility analysis (arXiv:2611.38265, Proposition 3.2):
a counterexample to Question 9.8 must be non-random.
-/

namespace OMA.R_every_real_k_below_random_R1_H3_R1
open OMA.S_every_real_k_below_random

/-- The random-source case of H3: a random sequence of unbounded excess is
dominated by itself. -/
def H1 : Prop :=
  ∀ U : List Bool →. List Bool, IsOptimal U →
    ∀ x : ℕ → Bool,
      (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg x n) + (c : ℕ∞)) →
      (∀ C : ℕ, ∃ n : ℕ, (n : ℕ∞) + (C : ℕ∞) < K U (initSeg x n)) →
        ∃ y : ℕ → Bool,
          (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)) ∧
            ∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg y n) + (d : ℕ∞)

/-- The remaining open case: a non-random sequence with unbounded excess has a
random K-upper bound. -/
def H2 : Prop :=
  ∀ U : List Bool →. List Bool, IsOptimal U →
    ∀ x : ℕ → Bool,
      (∀ C : ℕ, ∃ n : ℕ, (n : ℕ∞) + (C : ℕ∞) < K U (initSeg x n)) →
      (¬ ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg x n) + (c : ℕ∞)) →
        ∃ y : ℕ → Bool,
          (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)) ∧
            ∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg y n) + (d : ℕ∞)

theorem main : H1 → H2 → OMA.R_every_real_k_below_random_R1.H3 := by
  intro h1 h2 U hU x hx
  by_cases hrand : ∃ c : ℕ, ∀ n : ℕ,
      (n : ℕ∞) ≤ K U (initSeg x n) + (c : ℕ∞)
  · exact h1 U hU x hrand hx
  · exact h2 U hU x hx hrand

end OMA.R_every_real_k_below_random_R1_H3_R1
