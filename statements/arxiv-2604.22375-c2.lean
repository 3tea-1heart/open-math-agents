-- corrects: arxiv-2604.22375
import Mathlib

/-!
# Sets with visibly pushdown full preimage in a group are the recognisable sets

Source: https://arxiv.org/abs/2604.22375
Credit: @yhay81

Laura Ciobanu and Daniel Turaev, *Visibly Pushdown Languages in Groups*. The abstract conjectures
that, in any group, the class of sets whose full preimage is a visibly pushdown language is
precisely the class of recognisable sets. In the paper this is the conjecture labelled `conjecture1`:
in all groups, every `VPL^∀` set is recognisable, in other words `VPL^∀` and `REG^∀` are equal.

The former edition states Anisimov's theorem that a group has regular word problem if and only if
it is finite, which the paper quotes; it does not state the conjecture. This edition states the
conjecture.

Conventions, as in the paper. `X` is a finite generating set of the group `G`. The alphabet has two
different formal symbols for each `x ∈ X`: here `(x, true)` stands for `x` and `(x, false)` for its
inverse. `eval` is the projection from words to `G`. A set `S ⊆ G` is recognisable (`REG^∀`) if its
full preimage is regular, and `VPL^∀` if its full preimage is accepted by a visibly pushdown
automaton for some partition of the alphabet into call, internal and response letters.
Automata may be nondeterministic and acceptance is by final state, whatever the stack contains.
A stack is a list with its top first. The bottom symbol is not stored: the empty list is the
stack that carries only the bottom symbol, and a response letter read there sees the bottom symbol
(`none`) and does not remove it.

The paper's further questions, on equations with `VPL^∀` or `DCF^∀` constraints in free groups, on
the membership problem for `VPL^∃` sets, and on visibly pushdown normal forms, geodesics and
conjugacy languages, are not treated here.
-/

namespace OMA.S_arxiv_2604_22375_c2

/-- The three kinds of letters of a visibly pushdown alphabet. -/
inductive Kind
  | call
  | internal
  | response

/-- A nondeterministic visibly pushdown automaton with input alphabet `A`, states `Q` and
stack symbols `Γ` (the bottom symbol is not counted in `Γ`). -/
structure VPA (A Q Γ : Type*) where
  /-- the partition of the alphabet -/
  kind : A → Kind
  /-- initial states -/
  start : Set Q
  /-- accepting states -/
  accept : Set Q
  /-- on a call letter: the possible new states, each with the symbol that is pushed -/
  onCall : Q → A → Set (Q × Γ)
  /-- on an internal letter: the possible new states -/
  onInternal : Q → A → Set Q
  /-- on a response letter: the possible new states, given the top symbol (`none` is the bottom) -/
  onResponse : Q → A → Option Γ → Set Q

/-- The configurations (state, stack) that can follow the configuration `c` when `a` is read. -/
def VPA.next {A Q Γ : Type*} (M : VPA A Q Γ) (c : Q × List Γ) (a : A) : Set (Q × List Γ) :=
  match M.kind a with
  | .call => {d | ∃ γ, (d.1, γ) ∈ M.onCall c.1 a ∧ d.2 = γ :: c.2}
  | .internal => {d | d.1 ∈ M.onInternal c.1 a ∧ d.2 = c.2}
  | .response => {d | d.1 ∈ M.onResponse c.1 a c.2.head? ∧ d.2 = c.2.tail}

/-- The configurations that can be reached from a configuration in `C` by reading a word. -/
def VPA.run {A Q Γ : Type*} (M : VPA A Q Γ) (C : Set (Q × List Γ)) (w : List A) :
    Set (Q × List Γ) :=
  w.foldl (fun D a => {d | ∃ c ∈ D, d ∈ M.next c a}) C

/-- The accepted language: some run from an initial state with empty stack ends in an
accepting state. -/
def VPA.accepts {A Q Γ : Type*} (M : VPA A Q Γ) : Language A :=
  {w | ∃ c ∈ M.run {c | c.1 ∈ M.start ∧ c.2 = []} w, c.1 ∈ M.accept}

/-- A language is visibly pushdown if a visibly pushdown automaton with finitely many states and
stack symbols accepts it. -/
def IsVisiblyPushdown {A : Type*} (L : Language A) : Prop :=
  ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (M : VPA A Q Γ), M.accepts = L

/-- The element of `G` represented by a word in the formal symbols `x` and `x⁻¹`, `x ∈ X`. -/
def eval {G : Type*} [Group G] (X : Set G) (w : List (X × Bool)) : G :=
  (w.map fun p => if p.2 then (p.1 : G) else (p.1 : G)⁻¹).prod

/-- The full preimage of a subset of `G` in the words over the formal symbols. -/
def fullPreimage {G : Type*} [Group G] (X : Set G) (S : Set G) : Language (X × Bool) :=
  {w | eval X w ∈ S}

theorem main : ∀ (G : Type*) [Group G] (X : Set G), X.Finite → Subgroup.closure X = ⊤ →
    ∀ S : Set G, IsVisiblyPushdown (fullPreimage X S) ↔ (fullPreimage X S).IsRegular := by
  sorry

end OMA.S_arxiv_2604_22375_c2
