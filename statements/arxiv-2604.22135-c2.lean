-- corrects: arxiv-2604.22135
import Mathlib

/-!
# 132-avoiding permutations with bounded adjacent differences

Source: https://arxiv.org/abs/2604.22135 (Nathaniel Nadler)
Credit: @yhay81

For fixed `m`, let `A m n` be the number of permutations of length `n` that avoid the pattern `132`
and satisfy `|π (i + 1) - π i| ≤ m` for all `i`. The abstract conjectures that for each fixed `m`
the class has a finite-state structural decomposition leading to linear recurrences with constant
coefficients and rational generating functions, with growth constants increasing to `4`. In the
paper these are the conjectures `Finite-state structure` and `Monotonic growth constants`.

The former edition stated only that the maximum stands in one of the first `m` places or in the
last one, which the paper proves. This edition states both conjectures. For every `m ≥ 1`:

* Finite states. The state of a permutation of length `n ≥ 1` is the pair of `min (n - π 1) m` and
  the truth value of `π n = n` (values and places counted from `1`). There are natural numbers `c`,
  independent of `n`, such that the number of members of length `n + m + 1` in a given state is the
  sum, with the weights `c`, of the numbers of members of the lengths `n + 1, ..., n + m` in the
  various states. The paper asks for states determined by the configuration near the beginning of
  the permutation and does not specify them for general `m`; this pair is the choice made here.
  For length greater than `m`, by the paper's theorem on the maximum, its second component says that
  the maximum is not among the first `m` entries.
* The sequence `A m n` satisfies a linear recurrence with constant (integer) coefficients.
* Its generating function is a quotient `P / Q` of integer polynomials with `Q 0 = 1`.
* The limit `α m` of `(A m n) ^ (1 / n)` exists, `α 1 = 1`, `α m < α (m + 1)`, `α m < 4`, and
  `α m` tends to `4` as `m` grows.

In Lean a permutation of length `n` is a permutation of `Fin n`, so places and values start at `0`.

Not treated: the further directions in the last section of the paper, among them an explicit
recursive scheme for general `m`, the growth of the order of the recurrence with `m`, geometric
interpretations, and the relation to other pattern-avoiding classes.
-/

namespace OMA.S_arxiv_2604_22135_c2

/-- `π` avoids the pattern `132`: there are no `i < j < k` with `π i < π k < π j`. -/
def Avoids132 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k : Fin n, i < j ∧ j < k ∧ π i < π k ∧ π k < π j

/-- The adjacency bound `|π (i + 1) - π i| ≤ m` for all consecutive places. -/
def AdjacencyBound {n : ℕ} (m : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, (i : ℕ) + 1 = j → |((π j : ℕ) : ℤ) - ((π i : ℕ) : ℤ)| ≤ m

/-- The class of `132`-avoiding permutations of length `n` with the adjacency bound `m`. -/
def permClass (m n : ℕ) : Set (Equiv.Perm (Fin n)) :=
  {π | Avoids132 π ∧ AdjacencyBound m π}

/-- The number of members of length `n`. -/
noncomputable def A (m n : ℕ) : ℕ := (permClass m n).ncard

/-- The state of a permutation of length `n + 1`: the distance of its first entry from the
maximum, cut off at `m`, and whether the maximum is the last entry. -/
def state (m : ℕ) {n : ℕ} (π : Equiv.Perm (Fin (n + 1))) : Fin (m + 1) × Bool :=
  (⟨min (n - (π 0 : ℕ)) m, Nat.lt_succ_of_le (min_le_right _ _)⟩,
    decide (π (Fin.last n) = Fin.last n))

/-- The number of members of length `n + 1` in the state `s`. -/
noncomputable def stateCount (m n : ℕ) (s : Fin (m + 1) × Bool) : ℕ :=
  {π ∈ permClass m (n + 1) | state m π = s}.ncard

theorem main :
    (∀ m : ℕ, 1 ≤ m →
      (∃ c : Fin m → Fin (m + 1) × Bool → Fin (m + 1) × Bool → ℕ, ∀ n s,
        stateCount m (n + m) s = ∑ j : Fin m, ∑ t, c j s t * stateCount m (n + j) t) ∧
      (∃ E : LinearRecurrence ℤ, E.IsSolution fun n => (A m n : ℤ)) ∧
      (∃ P Q : Polynomial ℤ, Q.coeff 0 = 1 ∧
        PowerSeries.mk (fun n => (A m n : ℤ)) * (Q : PowerSeries ℤ) = (P : PowerSeries ℤ))) ∧
    ∃ α : ℕ → ℝ,
      (∀ m : ℕ, 1 ≤ m → Filter.Tendsto (fun n : ℕ => (A m n : ℝ) ^ (1 / (n : ℝ)))
        Filter.atTop (nhds (α m))) ∧
      α 1 = 1 ∧ (∀ m : ℕ, 1 ≤ m → α m < α (m + 1)) ∧ (∀ m : ℕ, 1 ≤ m → α m < 4) ∧
      Filter.Tendsto α Filter.atTop (nhds 4) := by
  sorry

end OMA.S_arxiv_2604_22135_c2
