-- corrects: mo-203562
import Mathlib

/-!
# Hamiltonian paths in the digraphs P_n on permutations close up, by the Eulerian trail principle

Source: https://mathoverflow.net/questions/203562
Credit: @yhay81

The vertices of `P_n` are the linear orders of `{1, …, n}`. An arrow goes from `v` to `w` exactly
when the permutation of the terminal length `n - 1` subsequence of `v` equals the permutation of
the initial length `n - 1` subsequence of `w`. The asker observed by computation that every
Hamiltonian path of `P_4` that starts at `(1, 2, 3, 4)` extends to a Hamiltonian cycle.
Question 2 asks whether this observation is a direct consequence of a known theorem.

`main` answers yes, for every `n ≥ 1` and every starting vertex, in three parts:
1. the general principle: in a finite directed multigraph in which every vertex has equal
   in-degree and out-degree, every trail that uses each edge exactly once is closed;
2. the vertices of `P_n` are the edges of such a multigraph on the permutations of `n - 1`
   symbols, and the arrows of `P_n` are exactly the pairs of consecutive edges;
3. hence every Hamiltonian path of `P_n` extends to a Hamiltonian cycle.

The former edition stated only the asker's observation for `P_4` and the start `(1, 2, 3, 4)`, not
a general theorem from which it follows. The reason used here (a Hamiltonian path is an Eulerian
trail in a graph on the permutations of `n - 1` symbols, so its ends match) is given by Ilya
Bogdanov in a comment under the question.

Not treated: Question 1 (literature and terminology), Question 3 (asymptotics of the number of
Hamiltonian cycles), and the number 13063680 of paths mentioned in the observation.

Conventions: `P_n` is written with `n + 1` in place of `n`, so `n` runs over all natural numbers.
A vertex is a permutation of `Fin (n + 1)`, sending a position to its rank. Two sequences have the
same permutation exactly when their entries at corresponding positions compare in the same way. A
Hamiltonian path is the list of its vertices; it extends to a Hamiltonian cycle when the same list,
read cyclically, is a cycle, that is, when there is also an arrow from its last to its first vertex.
-/

namespace OMA.S_mo_203562_c2

/-- The arrows of the digraph on the permutations of `n + 1` symbols: the terminal length `n`
subsequence of `v` and the initial length `n` subsequence of `w` are ordered in the same way. -/
def Arrow {n : ℕ} (v w : Equiv.Perm (Fin (n + 1))) : Prop :=
  ∀ i j : Fin n, v i.succ < v j.succ ↔ w i.castSucc < w j.castSucc

/-- `p` lists every element exactly once and each entry is related to the next one. -/
def IsHamPath {α : Type} (r : α → α → Prop) (p : List α) : Prop :=
  p.Nodup ∧ (∀ a, a ∈ p) ∧ p.IsChain r

/-- `p` lists every element exactly once and, read cyclically, each entry is related to the
next one; in particular the last entry is related to the first one. -/
def IsHamCycle {α : Type} (r : α → α → Prop) (p : List α) : Prop :=
  p.Nodup ∧ (∀ a, a ∈ p) ∧ (p : Cycle α).Chain r

/-- In a directed multigraph with vertex set `V` and edge set `E`, the edge `f` can follow the
edge `e`: the target of `e` is the source of `f`. A Hamiltonian path for this relation is a trail
that uses each edge exactly once (an Eulerian trail). -/
def Follows {V E : Type} (src tgt : E → V) (e f : E) : Prop := tgt e = src f

/-- Every vertex has equal out-degree and in-degree. -/
def Balanced {V E : Type} (src tgt : E → V) : Prop :=
  ∀ x : V, Nat.card {e : E // src e = x} = Nat.card {e : E // tgt e = x}

/-- Eulerian trails in finite balanced directed multigraphs are closed; the digraph on the
permutations of `n + 1` symbols is the digraph of consecutive edges of such a multigraph on the
permutations of `n` symbols; every Hamiltonian path in it extends to a Hamiltonian cycle. -/
theorem main :
    (∀ (V E : Type) [Finite E] (src tgt : E → V), Balanced src tgt →
      ∀ p : List E, IsHamPath (Follows src tgt) p → IsHamCycle (Follows src tgt) p) ∧
    (∀ n : ℕ, ∃ src tgt : Equiv.Perm (Fin (n + 1)) → Equiv.Perm (Fin n),
      Balanced src tgt ∧ ∀ v w, Arrow v w ↔ Follows src tgt v w) ∧
    (∀ (n : ℕ) (p : List (Equiv.Perm (Fin (n + 1)))),
      IsHamPath Arrow p → IsHamCycle Arrow p) := by
  sorry

end OMA.S_mo_203562_c2
