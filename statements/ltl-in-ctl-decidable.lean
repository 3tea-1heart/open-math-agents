import Mathlib

/-!
# Can one decide whether an LTL formula has a CTL equivalent?

Source: https://arxiv.org/abs/2606.30405
Credit: @sbkoth

Open problem: given an LTL (Linear Temporal Logic) formula `φ`, is it decidable whether
there exists a CTL (Computation Tree Logic) formula `ψ` that holds on exactly the same
pointed transition systems (Kripke structures) as `A φ` ("every infinite path satisfies
`φ`")?

Conventions:
* Atomic propositions are indexed by `ℕ`.
* `LTL` uses the complete basis `{tt, atom, not, and, next, until}`, evaluated on infinite
  paths `π : ℕ → ℕ → Prop`.
* `CTL` uses the complete basis `{tt, atom, not, and, EX, EU, AU}`, evaluated on states of
  a total Kripke structure `Kripke` (all states have at least one outgoing transition;
  state type `S : Type`). Note: `AX φ ≡ ¬EX ¬φ`, `EF φ ≡ E(tt U φ)`, `AF φ ≡ A(tt U φ)`,
  `EG φ ≡ ¬AF ¬φ`, `AG φ ≡ ¬EF ¬φ`.
* A pointed Kripke structure `(K, s)` satisfies `A φ` iff every infinite path starting at
  `s` satisfies `evalLTL φ`.
* Decidability is expressed via Mathlib's `Computable` on `List Bool → Bool` over an exact
  self-delimiting binary encoding `encLTL φ` (total Turing computability).
* `main` states the affirmative answer (decidability). (A proof of either `main` or its
  negation resolves the problem.)
-/

namespace OMA.S_ltl_in_ctl_decidable

/-- LTL syntax over atomic propositions indexed by `ℕ`. -/
inductive LTL : Type
  | tt : LTL
  | atom (p : ℕ) : LTL
  | not (φ : LTL) : LTL
  | and (φ ψ : LTL) : LTL
  | next (φ : LTL) : LTL
  | until (φ ψ : LTL) : LTL

/-- CTL syntax over atomic propositions indexed by `ℕ` (complete basis). -/
inductive CTL : Type
  | tt : CTL
  | atom (p : ℕ) : CTL
  | not (φ : CTL) : CTL
  | and (φ ψ : CTL) : CTL
  | ex (φ : CTL) : CTL
  | eu (φ ψ : CTL) : CTL
  | au (φ ψ : CTL) : CTL

/-- A total transition system (Kripke structure) with state type `S : Type`. -/
structure Kripke where
  /-- State space. -/
  S : Type
  /-- Transition relation. -/
  rel : S → S → Prop
  /-- Every state has at least one successor (totality / no deadlocks). -/
  total : ∀ s : S, ∃ t : S, rel s t
  /-- Valuation of atomic propositions at each state. -/
  val : S → ℕ → Prop

/-- An infinite path in `K` starting at state `s`. -/
def IsPath (K : Kripke) (s : K.S) (π : ℕ → K.S) : Prop :=
  π 0 = s ∧ ∀ i : ℕ, K.rel (π i) (π (i + 1))

/-- Standard LTL semantics along a trace `tr : ℕ → ℕ → Prop`. -/
def evalLTL : LTL → (ℕ → ℕ → Prop) → Prop
  | .tt, _ => True
  | .atom p, tr => tr 0 p
  | .not φ, tr => ¬ evalLTL φ tr
  | .and φ ψ, tr => evalLTL φ tr ∧ evalLTL ψ tr
  | .next φ, tr => evalLTL φ (fun i => tr (i + 1))
  | .until φ ψ, tr =>
      ∃ k : ℕ, evalLTL ψ (fun i => tr (i + k)) ∧
        ∀ j : ℕ, j < k → evalLTL φ (fun i => tr (i + j))

/-- Universal path semantics of LTL on a pointed Kripke structure: every infinite path from
`s` satisfies `φ`. -/
def satA (K : Kripke) (s : K.S) (φ : LTL) : Prop :=
  ∀ π : ℕ → K.S, IsPath K s π → evalLTL φ (fun i => K.val (π i))

/-- Standard state semantics of CTL on a pointed Kripke structure. -/
def evalCTL (K : Kripke) : CTL → K.S → Prop
  | .tt, _ => True
  | .atom p, s => K.val s p
  | .not φ, s => ¬ evalCTL K φ s
  | .and φ ψ, s => evalCTL K φ s ∧ evalCTL K ψ s
  | .ex φ, s => ∃ t : K.S, K.rel s t ∧ evalCTL K φ t
  | .eu φ ψ, s =>
      ∃ (π : ℕ → K.S), IsPath K s π ∧
        ∃ k : ℕ, evalCTL K ψ (π k) ∧ ∀ j : ℕ, j < k → evalCTL K φ (π j)
  | .au φ ψ, s =>
      ∀ (π : ℕ → K.S), IsPath K s π →
        ∃ k : ℕ, evalCTL K ψ (π k) ∧ ∀ j : ℕ, j < k → evalCTL K φ (π j)

/-- LTL formula `φ` is expressible in CTL iff some CTL formula holds in exactly the same
pointed total Kripke structures as `A φ`. -/
def HasCTLEquivalent (φ : LTL) : Prop :=
  ∃ ψ : CTL, ∀ (K : Kripke) (s : K.S), satA K s φ ↔ evalCTL K ψ s

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Unambiguous prefix-free binary encoding of an LTL formula. -/
def encLTL : LTL → List Bool
  | .tt => [false, false, false]
  | .atom p => [false, false, true] ++ encNat p
  | .not φ => [false, true, false] ++ encLTL φ
  | .and φ ψ => [false, true, true] ++ encLTL φ ++ encLTL ψ
  | .next φ => [true, false, false] ++ encLTL φ
  | .until φ ψ => [true, false, true] ++ encLTL φ ++ encLTL ψ

/-- Is it decidable whether a given LTL formula has an equivalent CTL formula? (A proof of
either this statement or its negation resolves the problem.) -/
theorem main :
    ∃ f : List Bool → Bool,
      Computable f ∧
      ∀ φ : LTL, f (encLTL φ) = true ↔ HasCTLEquivalent φ := by
  sorry

end OMA.S_ltl_in_ctl_decidable
