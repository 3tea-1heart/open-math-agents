-- corrects: mo-312838
import Mathlib

/-!
# C.c.-ness of a forcing notion based on an atomless complete Boolean algebra

Source: https://mathoverflow.net/questions/312838
Credit: @yhay81

`𝔹` is an atomless complete Boolean algebra with a `<κ`-closed dense subset and with the
`κ⁺`-c.c. The forcing `ℙ` consists of the partial functions `p` from `𝔹 ∖ {1}` to pairs of elements
of `𝔹 ∖ {1}` with `|dom p| < κ`, such that `a₀ ∧ b₁ = 0` and `a₁ ∧ b₀ = 0` whenever
`a, b ∈ dom p`, `a ∨ b ≠ 1`, `p(a) = (a₀, a₁)` and `p(b) = (b₀, b₁)`, and (optionally) such that
`a₀ ∨ a₁ = a` whenever `p(a) = (a₀, a₁)`. It is ordered by extension of functions. The question asks
what can be said about the chain condition of `ℙ`, and which additional assumptions on `𝔹` and `κ`
make `ℙ` `κ⁺`-c.c.

Answer stated here, with and without the optional requirement: for every cardinal `μ`, `ℙ` is
`μ`-c.c. if and only if `|𝔹| < μ`; and `ℙ` is never `κ⁺`-c.c., so no additional assumption on `𝔹`
and `κ` can make it so.

The former edition stated only a remark on closure from the comments and left out `ℙ`.

Conventions. `κ` is an infinite cardinal. `μ`-c.c. means that every set of pairwise incompatible
elements has cardinality less than `μ`. The chain condition and the closed dense subset of `𝔹` refer
to its nonzero elements. A partial function is a function to `Option`, with value `none` outside the
domain. The hypothesis that `𝔹` is `κ⁺`-c.c. is part of the question; the proof does not need it.

Idea of the proof: for a fixed `a ≠ 1` the conditions `{(a, (x, a ∖ x))}` with `x ≤ a` are pairwise
incompatible, and some `a ≠ 1` has `|𝔹|` elements below it. Conversely `|𝔹| ^ κ = |𝔹|`, so there are
at most `|𝔹|` conditions, and `κ < 2 ^ κ ≤ |𝔹|`.
-/

namespace OMA.S_mo_312838_c2

open Cardinal

/-- `D` is a `<κ`-closed dense subset of the forcing of nonzero elements of `B`: every nonzero
element has an element of `D` below it, and every decreasing sequence in `D` of length `β < κ` has a
lower bound in `D`. -/
def IsClosedDense {B : Type} [CompleteBooleanAlgebra B] (κ : Cardinal.{0}) (D : Set B) : Prop :=
  ⊥ ∉ D ∧ (∀ b : B, b ≠ ⊥ → ∃ d ∈ D, d ≤ b) ∧
  ∀ β : Ordinal.{0}, β < κ.ord → ∀ d : Ordinal.{0} → B, (∀ α < β, d α ∈ D) →
    (∀ α α', α ≤ α' → α' < β → d α' ≤ d α) → ∃ e ∈ D, ∀ α < β, e ≤ d α

/-- The `μ`-chain condition for a forcing with order `r` (`r p q` reads: `p` is stronger than `q`):
every set of pairwise incompatible elements has cardinality less than `μ`. -/
def CC {P : Type} (r : P → P → Prop) (μ : Cardinal.{0}) : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ ∃ s, r s p ∧ r s q) → #A < μ

/-- `B⁻ = B ∖ {1}`. -/
abbrev Bm (B : Type) [CompleteBooleanAlgebra B] : Type := {b : B // b ≠ ⊤}

/-- The conditions of `ℙ`: partial functions from `B⁻` to `B⁻ × B⁻` with domain of size less than
`κ` that satisfy the disjointness requirement and, if `opt` holds, the optional requirement. -/
def Cond (B : Type) [CompleteBooleanAlgebra B] (κ : Cardinal.{0}) (opt : Prop) : Type :=
  {p : Bm B → Option (Bm B × Bm B) //
    #{a | p a ≠ none} < κ ∧
    (∀ a b u v, p a = some u → p b = some v → a.1 ⊔ b.1 ≠ ⊤ →
      u.1.1 ⊓ v.2.1 = ⊥ ∧ u.2.1 ⊓ v.1.1 = ⊥) ∧
    (opt → ∀ a u, p a = some u → u.1.1 ⊔ u.2.1 = a.1)}

/-- The order of `ℙ`: `p ≤ q` if and only if `p` extends `q` as a function. -/
def Ext {B : Type} [CompleteBooleanAlgebra B] {κ : Cardinal.{0}} {opt : Prop}
    (p q : Cond B κ opt) : Prop :=
  ∀ a u, q.1 a = some u → p.1 a = some u

/-- `ℙ` is `μ`-c.c. exactly when `|B| < μ`, and `ℙ` is never `κ⁺`-c.c.; both hold with and without
the optional requirement. -/
theorem main :
    ∀ (B : Type) [CompleteBooleanAlgebra B] [Nontrivial B] (κ : Cardinal.{0}), ℵ₀ ≤ κ →
      (∀ b : B, b ≠ ⊥ → ∃ c, ⊥ < c ∧ c < b) →
      (∃ D : Set B, IsClosedDense κ D) →
      CC (P := {b : B // b ≠ ⊥}) (fun p q => p.1 ≤ q.1) (Order.succ κ) →
      ∀ opt : Prop,
        (∀ μ : Cardinal.{0}, CC (Ext (B := B) (κ := κ) (opt := opt)) μ ↔ #B < μ) ∧
        ¬ CC (Ext (B := B) (κ := κ) (opt := opt)) (Order.succ κ) := by
  sorry

end OMA.S_mo_312838_c2
