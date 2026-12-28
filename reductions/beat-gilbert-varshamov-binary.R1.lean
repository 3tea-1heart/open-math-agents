import OMAStatements.S_beat_gilbert_varshamov_binary

/-
Reduction of `beat-gilbert-varshamov-binary` eliminating `sSup` and `Filter.atTop`:
- `H1`: (a) For all `n, d`, the supremum `A2 n d` is attained by a valid finite binary code;
  (b) any valid binary code `S` of length `n ≥ 1` and minimum distance `d` with
  `2 ^ (r * n) ≤ |S|` witnesses rate `(1 / n) * log₂ (A2 n d) ≥ r`.
- `H2`: the equivalent explicit-code formulation: there exist `δ ∈ (0, 1/2)` and `ε > 0` such that
  for arbitrarily large `n ≥ 1`, there exists a binary code `S ⊆ {0, 1}^n` of minimum Hamming
  distance at least `dOf δ n` and size at least `2 ^ ((1 - H2 δ + ε) * n)`.
-/

namespace OMA.R_beat_gilbert_varshamov_binary_R1

open OMA.S_beat_gilbert_varshamov_binary

def H1 : Prop :=
  (∀ n d : ℕ, ∃ S : Finset (Word n),
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → hammingDist u v ≥ d) ∧ (S.card : ℝ) = A2 n d) ∧
  (∀ (n d : ℕ) (r : ℝ) (S : Finset (Word n)),
    1 ≤ n →
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → hammingDist u v ≥ d) →
    (2 : ℝ) ^ (r * (n : ℝ)) ≤ (S.card : ℝ) →
    r ≤ (1 / (n : ℝ)) * Real.logb 2 (A2 n d))

def H2 : Prop :=
  ∃ δ ∈ Set.Ioo (0 : ℝ) (1 / 2), ∃ ε > 0, ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧
    ∃ S : Finset (Word n),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v → hammingDist u v ≥ dOf δ n) ∧
      (2 : ℝ) ^ ((1 - (-(δ * Real.logb 2 δ + (1 - δ) * Real.logb 2 (1 - δ))) + ε) * (n : ℝ)) ≤ (S.card : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_beat_gilbert_varshamov_binary.main := by
  rintro ⟨-, hlog⟩ ⟨δ, hδ, ε, hε, hex⟩
  refine ⟨δ, hδ, ε, hε, Filter.frequently_atTop.2 fun N => ?_⟩
  obtain ⟨n, hnN, hn1, S, hS, hcard⟩ := hex N
  exact ⟨n, hnN, hlog n (dOf δ n) (1 - OMA.S_beat_gilbert_varshamov_binary.H2 δ + ε) S hn1 hS hcard⟩

end OMA.R_beat_gilbert_varshamov_binary_R1
