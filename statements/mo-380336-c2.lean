-- corrects: mo-380336
import Mathlib

/-!
# The list reaping number equals the reaping number

Source: https://mathoverflow.net/questions/380336
Credit: @yhay81

The source defines two cardinals.
* The reaping number `𝔯`: the least size of a family `E` of infinite subsets of `ω` such that every
  `f : ω → {0,1}` is constant on some member of `E`.
* The list reaping number `𝔩`: the least size of a family `E` of infinite subsets of `ω` for which
  there is a sequence `L₀, L₁, ...` of 2-element sets such that every `f` in the product of the
  `Lₙ` is constant on some member of `E`.

It notes `𝔩 ≤ 𝔯` and asks: is `𝔩 < 𝔯` consistent with ZFC?

Stated here: `𝔩 = 𝔯`. This answers the question negatively: the equality has an elementary proof
in ZFC (sketched below), so `𝔩 < 𝔯` is refutable in ZFC, hence not consistent with it. The Lean
theorem is the equality; the passage from it to the consistency question is this remark, and is not
formalized. Comments under the question guess this equality and discuss special cases (a point
common to all lists; finitely many different lists).

The former edition stated only a remark on the graph `K_{3,3}` from a comment under the question,
and nothing about `𝔩` or `𝔯`.

Conventions: `ω` is `ℕ`. The lists are 2-element subsets of an arbitrary type `α : Type`; only
countably many points occur in a sequence of lists, so this loses no generality. Both infima are
over non-empty sets of cardinals, because the family of all infinite subsets of `ℕ` is neither
2-colorable nor 2-list-colorable.

Proof idea of `𝔯 ≤ 𝔩`: write `Lₙ = {aₙ, bₙ}`. For each infinite `e` there is an infinite `e'` such
that every `g : ℕ → {0,1}` non-constant on `e'` gives a choice function (`aₙ` if `g n = 0`, else
`bₙ`) that is non-constant on `e`. If two lists with index in `e` are disjoint, `e' = e` works.
Otherwise some point `x` lies in `Lₙ` for infinitely many `n` in `e`, and `e'` is an infinite set of
such `n` on which `x` is always `aₙ` or always `bₙ`. So a family of fewer than `𝔯` infinite sets is
2-list-colorable.
-/

namespace OMA.S_mo_380336_c2

open Cardinal

/-- The hypergraph `(ℕ, E)` is 2-colorable: some `f : ℕ → {0,1}` is constant on no member of `E`. -/
def TwoColorable (E : Set (Set ℕ)) : Prop :=
  ∃ f : ℕ → Fin 2, ∀ e ∈ E, ¬ ∃ c, ∀ n ∈ e, f n = c

/-- The hypergraph `(ℕ, E)` is 2-list-colorable: for every sequence `L` of 2-element sets, some `f`
with `f n ∈ L n` for all `n` is constant on no member of `E`. -/
def TwoListColorable (E : Set (Set ℕ)) : Prop :=
  ∀ (α : Type) (L : ℕ → Set α), (∀ n, (L n).ncard = 2) →
    ∃ f : ℕ → α, (∀ n, f n ∈ L n) ∧ ∀ e ∈ E, ¬ ∃ c, ∀ n ∈ e, f n = c

/-- The reaping number `𝔯`. -/
noncomputable def reapingNumber : Cardinal.{0} :=
  sInf {κ | ∃ E : Set (Set ℕ), (∀ e ∈ E, e.Infinite) ∧ ¬ TwoColorable E ∧ #E = κ}

/-- The list reaping number `𝔩`. -/
noncomputable def listReapingNumber : Cardinal.{0} :=
  sInf {κ | ∃ E : Set (Set ℕ), (∀ e ∈ E, e.Infinite) ∧ ¬ TwoListColorable E ∧ #E = κ}

/-- `𝔩 = 𝔯`; in particular `𝔩 < 𝔯` never holds. -/
theorem main : listReapingNumber = reapingNumber := by
  sorry

end OMA.S_mo_380336_c2
