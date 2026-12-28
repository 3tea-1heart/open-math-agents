import OMAReductions.R_every_real_k_below_random_R1_H3_R1

/-!
# Reduction of H2: isolate Wang incompatibility.

H2 asks for a random K-upper bound of a non-random sequence `x` with unbounded
excess.  Following Wang (arXiv:2611.38265, Proposition 3.2 and Question 8.3),
write `J(x)` for "`x` is incompatible with some real", i.e. there is a real
`z` that has no common K-upper bound with `x`.

`H1` is the existence of a random sequence for each optimal machine (already
known from the Levin--Schnorr theorem).  If `x` is compatible with every real,
then `x` is compatible with that random sequence `w`; a common K-upper bound
`u` of `x` and `w` is itself random, because a K-upper bound of a random
sequence is random.  This proves `H2` from `H1` on the class where `J(x)` fails.

`H2` is the remaining incompatibility branch: every non-random `x` with
unbounded excess that satisfies `J(x)` has a random K-upper bound.
-/

namespace OMA.R_every_real_k_below_random_R1_H3_R1_H2_R1
open OMA.S_every_real_k_below_random

/-- Existence of a random sequence for each optimal prefix-free machine. -/
def H1 : Prop :=
  ∀ U : List Bool →. List Bool, IsOptimal U →
    ∃ y : ℕ → Bool, ∃ c : ℕ, ∀ n : ℕ,
      (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)

/-- Incompatibility branch: if `x` has no common K-upper bound with some real,
then a non-random `x` of unbounded excess still has a random K-upper bound. -/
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
        ∃ y : ℕ → Bool,
          (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)) ∧
            ∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg y n) + (d : ℕ∞)

/-- Compatibility is symmetric: common K-upper bounds are unordered. -/
lemma compatible_symm {U : List Bool →. List Bool} {x z : ℕ → Bool}
    (h : ∃ u : ℕ → Bool,
      (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
        (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg z n) ≤ K U (initSeg u n) + (d : ℕ∞))) :
    ∃ u : ℕ → Bool,
      (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg z n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
        (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) := by
  obtain ⟨u, hx, hz⟩ := h
  exact ⟨u, hz, hx⟩

/-- Incompatibility is closed upward in the K-degrees (Wang, Proposition 3.2(a)):
if `x ≤_K x'` and `x` is incompatible with `z`, then `x'` is incompatible with `z`. -/
lemma incompatible_upward {U : List Bool →. List Bool} {x x' z : ℕ → Bool}
    (hxx' : ∃ d : ℕ, ∀ n : ℕ,
      K U (initSeg x n) ≤ K U (initSeg x' n) + (d : ℕ∞))
    (hinc : ¬ ∃ u : ℕ → Bool,
      (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
        (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg z n) ≤ K U (initSeg u n) + (d : ℕ∞))) :
    ¬ ∃ u : ℕ → Bool,
      (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg x' n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
        (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg z n) ≤ K U (initSeg u n) + (d : ℕ∞)) := by
  intro h
  apply hinc
  obtain ⟨u, hx'u, hzu⟩ := h
  obtain ⟨d1, hd1⟩ := hxx'
  obtain ⟨d2, hd2⟩ := hx'u
  refine ⟨u, ⟨d1 + d2, ?_⟩, hzu⟩
  intro n
  calc
    K U (initSeg x n) ≤ K U (initSeg x' n) + (d1 : ℕ∞) := hd1 n
    _ ≤ (K U (initSeg u n) + (d2 : ℕ∞)) + (d1 : ℕ∞) :=
        add_le_add (hd2 n) le_rfl
    _ = K U (initSeg u n) + ((d1 + d2 : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, add_assoc, add_comm (d2 : ℕ∞) (d1 : ℕ∞)]

/-- A random real has itself as a compatibility witness with any real it
K-bounds (Wang, Proposition 3.2(b)). -/
lemma compatible_random_of_random_upper_bound {U : List Bool →. List Bool}
    {x y : ℕ → Bool}
    (hxy : ∃ d : ℕ, ∀ n : ℕ,
      K U (initSeg x n) ≤ K U (initSeg y n) + (d : ℕ∞)) :
    ∃ u : ℕ → Bool,
      (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
        (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg y n) ≤ K U (initSeg u n) + (d : ℕ∞)) := by
  refine ⟨y, hxy, ⟨0, ?_⟩⟩
  intro n
  simpa using le_rfl

/-- A K-upper bound of a random sequence is random (Wang, Proposition 3.2). -/
lemma random_of_upper_bound {U : List Bool →. List Bool} {w u : ℕ → Bool}
    {c d : ℕ}
    (hw : ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg w n) + (c : ℕ∞))
    (hwu : ∀ n : ℕ, K U (initSeg w n) ≤ K U (initSeg u n) + (d : ℕ∞)) :
    ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg u n) + ((c + d : ℕ) : ℕ∞) := by
  intro n
  calc
    (n : ℕ∞) ≤ K U (initSeg w n) + (c : ℕ∞) := hw n
    _ ≤ (K U (initSeg u n) + (d : ℕ∞)) + (c : ℕ∞) :=
        add_le_add (hwu n) le_rfl
    _ = K U (initSeg u n) + ((c + d : ℕ) : ℕ∞) := by
        rw [Nat.cast_add, add_assoc, add_comm (d : ℕ∞) (c : ℕ∞)]

/-- Compatibility with a random real gives a random K-upper bound
(Wang, Proposition 3.2(b)): a common upper bound of a random sequence and `x`
is random and K-bounds `x`. -/
lemma random_upper_bound_of_compatible_random {U : List Bool →. List Bool}
    {x w : ℕ → Bool}
    (hw : ∃ c : ℕ, ∀ n : ℕ,
      (n : ℕ∞) ≤ K U (initSeg w n) + (c : ℕ∞))
    (hc : ∃ u : ℕ → Bool,
      (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
        (∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg w n) ≤ K U (initSeg u n) + (d : ℕ∞))) :
    ∃ y : ℕ → Bool,
      (∃ c : ℕ, ∀ n : ℕ, (n : ℕ∞) ≤ K U (initSeg y n) + (c : ℕ∞)) ∧
        ∃ d : ℕ, ∀ n : ℕ,
          K U (initSeg x n) ≤ K U (initSeg y n) + (d : ℕ∞) := by
  obtain ⟨u, hxu, hwu⟩ := hc
  obtain ⟨dx, hdx⟩ := hxu
  obtain ⟨dw, hdw⟩ := hwu
  obtain ⟨cw, hw⟩ := hw
  exact ⟨u, ⟨cw + dw, random_of_upper_bound hw hdw⟩, dx, hdx⟩

theorem main : H1 → H2 → OMA.R_every_real_k_below_random_R1_H3_R1.H2 := by
  intro hE hJ U hU x hxunb hxnon
  obtain ⟨w, cw, hw⟩ := hE U hU
  by_cases hall : ∀ z : ℕ → Bool,
      ∃ u : ℕ → Bool,
        (∃ d : ℕ, ∀ n : ℕ,
            K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
          (∃ d : ℕ, ∀ n : ℕ,
            K U (initSeg z n) ≤ K U (initSeg u n) + (d : ℕ∞))
  · obtain ⟨u, hxu, hwu⟩ := hall w
    exact random_upper_bound_of_compatible_random ⟨cw, hw⟩ ⟨u, hxu, hwu⟩
  · have hJx : ∃ z : ℕ → Bool,
        ¬ ∃ u : ℕ → Bool,
          (∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg x n) ≤ K U (initSeg u n) + (d : ℕ∞)) ∧
            (∃ d : ℕ, ∀ n : ℕ,
              K U (initSeg z n) ≤ K U (initSeg u n) + (d : ℕ∞)) := by
      by_contra h
      apply hall
      intro z
      by_contra hz
      exact h ⟨z, hz⟩
    exact hJ U hU x hxunb hxnon hJx

end OMA.R_every_real_k_below_random_R1_H3_R1_H2_R1
