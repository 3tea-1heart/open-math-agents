import OMAStatements.S_every_real_k_below_random

/-!
# Reduction R1: bounded versus unbounded excess over the length.

For an optimal prefix-free machine `U`, each real `x` falls in one of two cases
(Wang, arXiv:2611.38265, Sections 7 and 8):

* `K U (x|n) <= n + C` for some constant `C` (bounded excess).  In this case
  any random sequence is a K-upper bound of `x` (Wang, Prop. 7.1).
* `K U (x|n) - n` is unbounded.  This is the remaining open case, for which
  Wang's gauge criterion (Cor. 8.2) gives necessary conditions.

`H1` proves the bounded case assuming one random sequence exists.
`H2` asks for the existence of a random sequence for each optimal machine
(the Levin--Schnorr / measure theorem).  `H3` is the unbounded case.
-/

namespace OMA.R_every_real_k_below_random_R1
open OMA.S_every_real_k_below_random

/-- Bounded excess: any random sequence is a K-upper bound. -/
def H1 : Prop :=
  ∀ U : List Bool →. List Bool, IsOptimal U →
    (∃ y : ℕ → Bool, ∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)) →
      ∀ x : ℕ → Bool,
        (∃ C : ℕ, ∀ n : ℕ, K U (initSeg x n) ≤ (n : ℕ∞) + (C : ℕ∞)) →
          ∃ y : ℕ → Bool,
            (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)) ∧
              ∃ d : ℕ, ∀ n : ℕ,
                K U (initSeg x n) ≤ K U (initSeg y n) + (d : ℕ∞)

/-- Existence of a random sequence for each optimal prefix-free machine. -/
def H2 : Prop :=
  ∀ U : List Bool →. List Bool, IsOptimal U →
    ∃ y : ℕ → Bool, ∃ c : ℕ, ∀ n : ℕ,
      (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)

/-- Unbounded excess: the remaining open case. -/
def H3 : Prop :=
  ∀ U : List Bool →. List Bool, IsOptimal U →
    ∀ x : ℕ → Bool,
      (∀ C : ℕ, ∃ n : ℕ, (n : ℕ∞) + (C : ℕ∞) < K U (initSeg x n)) →
        ∃ y : ℕ → Bool,
          (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)) ∧
            ∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg y n) + (d : ℕ∞)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_every_real_k_below_random.main := by
  intro h1 h2 h3 U hU x
  by_cases hb : ∃ C : ℕ, ∀ n : ℕ, K U (initSeg x n) ≤ (n : ℕ∞) + (C : ℕ∞)
  · obtain ⟨C, hC⟩ := hb
    obtain ⟨y, hy⟩ := h2 U hU
    exact h1 U hU ⟨y, hy⟩ x ⟨C, hC⟩
  · push_neg at hb
    exact h3 U hU x hb

end OMA.R_every_real_k_below_random_R1
