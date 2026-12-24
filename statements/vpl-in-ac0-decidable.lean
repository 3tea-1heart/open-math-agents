import Mathlib

/-!
# Is it decidable whether a visibly pushdown language is in AC0?

Source: https://arxiv.org/abs/2302.13116
Reference: S. Göller, N. Grosshans (2026), visibly pushdown languages in `AC⁰`.
Credit: @sbkoth

Open problem: given a deterministic visibly pushdown automaton (DVPA) `A` over a partitioned
alphabet `Σ = Σ_c ⊔ Σ_r ⊔ Σ_i` (call, return, and internal letters), is it decidable whether
the language accepted by `A` belongs to (non-uniform) `AC⁰`—i.e., admits a family of
unbounded fan-in `AND`/`OR`/`NOT` Boolean circuits of constant depth and polynomial size?

Conventions:
* `EncDVPA` encodes a finite deterministic visibly pushdown automaton as a tuple
  `(numCalls, numRet, numInt, numStates, numStack, start, accept, transCall, transRet, transInt)`
  (which has an automatic `Primcodable` instance in Mathlib for `Computable`).
* `ValidDVPA` ensures all indices are in range and every valid state/letter (and stack-top
  `Option ℕ`, with `none` representing the empty stack) has a unique transition entry.
* Words of length `n` over the finite alphabet of size `α = numCalls + numRet + numInt` are
  presented to circuits via their one-hot encoding `Fin (n * α) → Bool` (equivalent in
  `AC⁰` to fixed-width binary encoding since `α` is constant for fixed `A`).
* `AC0Circuit m` uses straight-line unbounded fan-in `AND`, `OR`, and `NOT` gates with
  size defined as total gate count plus total fan-in (wires), and depth defined as the maximum
  gate depth along the DAG. (Out-of-range references evaluate to `false`.)
* `main` states the affirmative answer (decidable). (A proof of either `main` or its
  negation resolves the problem.)
-/

namespace OMA.S_vpl_in_ac0_decidable

/-- A letter of a visibly pushdown alphabet, tagged as call, return, or internal. -/
inductive VPLetter : Type
  | call (a : ℕ) : VPLetter
  | ret (a : ℕ) : VPLetter
  | internal (a : ℕ) : VPLetter

/-- Finite deterministic visibly pushdown automaton represented as a tuple:
`(numCalls, numRet, numInt, numStates, numStack, start, accept, transCall, transRet, transInt)`.
A call transition is `(q, a, q', γ)`, a return transition is `(q, a, top, q')` (where
`top = none` matches the empty stack), and an internal transition is `(q, a, q')`. -/
abbrev EncDVPA : Type :=
  ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ×
  List ℕ ×
  List (ℕ × ℕ × ℕ × ℕ) ×
  List (ℕ × ℕ × Option ℕ × ℕ) ×
  List (ℕ × ℕ × ℕ)

/-- Alphabet size `|Σ_c| + |Σ_r| + |Σ_i|`. -/
def EncDVPA.alphaSize (A : EncDVPA) : ℕ := A.1 + A.2.1 + A.2.2.1

/-- Number of call letters. -/
def EncDVPA.numCalls (A : EncDVPA) : ℕ := A.1

/-- Number of return letters. -/
def EncDVPA.numRet (A : EncDVPA) : ℕ := A.2.1

/-- Number of internal letters. -/
def EncDVPA.numInt (A : EncDVPA) : ℕ := A.2.2.1

/-- Number of control states. -/
def EncDVPA.numStates (A : EncDVPA) : ℕ := A.2.2.2.1

/-- Number of stack symbols. -/
def EncDVPA.numStack (A : EncDVPA) : ℕ := A.2.2.2.2.1

/-- Initial state index. -/
def EncDVPA.start (A : EncDVPA) : ℕ := A.2.2.2.2.2.1

/-- Accepting state indices. -/
def EncDVPA.accept (A : EncDVPA) : List ℕ := A.2.2.2.2.2.2.1

/-- Call transition table: `(q, a, q', γ)`. -/
def EncDVPA.transCall (A : EncDVPA) : List (ℕ × ℕ × ℕ × ℕ) := A.2.2.2.2.2.2.2.1

/-- Return transition table: `(q, a, top, q')`. -/
def EncDVPA.transRet (A : EncDVPA) : List (ℕ × ℕ × Option ℕ × ℕ) := A.2.2.2.2.2.2.2.2.1

/-- Internal transition table: `(q, a, q')`. -/
def EncDVPA.transInt (A : EncDVPA) : List (ℕ × ℕ × ℕ) := A.2.2.2.2.2.2.2.2.2

/-- Whether a letter belongs to the alphabet of `A`. -/
def validLetter (A : EncDVPA) : VPLetter → Prop
  | .call a => a < A.numCalls
  | .ret a => a < A.numRet
  | .internal a => a < A.numInt

/-- Canonical index of a valid letter in `{0, …, alphaSize A - 1}`. -/
def letterIndex (A : EncDVPA) : VPLetter → ℕ
  | .call a => a
  | .ret a => A.numCalls + a
  | .internal a => A.numCalls + A.numRet + a

/-- Well-formedness and determinism/totality of a DVPA. -/
def ValidDVPA (A : EncDVPA) : Prop :=
  A.start < A.numStates ∧
  (∀ q ∈ A.accept, q < A.numStates) ∧
  (∀ t ∈ A.transCall,
    t.1 < A.numStates ∧ t.2.1 < A.numCalls ∧ t.2.2.1 < A.numStates ∧ t.2.2.2 < A.numStack) ∧
  (∀ t ∈ A.transRet,
    t.1 < A.numStates ∧ t.2.1 < A.numRet ∧
    (∀ γ, t.2.2.1 = some γ → γ < A.numStack) ∧ t.2.2.2 < A.numStates) ∧
  (∀ t ∈ A.transInt,
    t.1 < A.numStates ∧ t.2.1 < A.numInt ∧ t.2.2 < A.numStates) ∧
  (∀ q < A.numStates, ∀ a < A.numCalls,
    (A.transCall.filter (fun t => t.1 == q && t.2.1 == a)).length = 1) ∧
  (∀ q < A.numStates, ∀ a < A.numRet,
    (A.transRet.filter (fun t => t.1 == q && t.2.1 == a && t.2.2.1.isNone)).length = 1 ∧
    ∀ γ < A.numStack,
      (A.transRet.filter (fun t => t.1 == q && t.2.1 == a && t.2.2.1 == some γ)).length = 1) ∧
  (∀ q < A.numStates, ∀ a < A.numInt,
    (A.transInt.filter (fun t => t.1 == q && t.2.1 == a)).length = 1)

/-- Single deterministic transition step on configuration `(state, stack)`. -/
def dvpaStep (A : EncDVPA) (cfg : ℕ × List ℕ) : VPLetter → ℕ × List ℕ
  | .call a =>
    match A.transCall.find? (fun t => t.1 == cfg.1 && t.2.1 == a) with
    | some (_, _, q', γ) => (q', γ :: cfg.2)
    | none => cfg
  | .ret a =>
    match cfg.2 with
    | [] =>
      match A.transRet.find? (fun t => t.1 == cfg.1 && t.2.1 == a && t.2.2.1.isNone) with
      | some (_, _, _, q') => (q', [])
      | none => cfg
    | γ :: rest =>
      match A.transRet.find? (fun t => t.1 == cfg.1 && t.2.1 == a && t.2.2.1 == some γ) with
      | some (_, _, _, q') => (q', rest)
      | none => cfg
  | .internal a =>
    match A.transInt.find? (fun t => t.1 == cfg.1 && t.2.1 == a) with
    | some (_, _, q') => (q', cfg.2)
    | none => cfg

/-- Acceptance predicate of a DVPA on a word of visibly pushdown letters. -/
def dvpaAccepts (A : EncDVPA) (w : List VPLetter) : Bool :=
  (w.foldl (dvpaStep A) (A.start, [])).1 ∈ A.accept

/-- One-hot Boolean encoding of a word `w` over the alphabet of `A`. -/
def encodeWord (A : EncDVPA) (n : ℕ) (w : List VPLetter) : Fin (n * A.alphaSize) → Bool :=
  fun i =>
    let pos := i.val / A.alphaSize
    let ch := i.val % A.alphaSize
    match w[pos]? with
    | some l => decide (letterIndex A l = ch)
    | none => false

/-- An unbounded fan-in Boolean gate on `m` input bits. -/
inductive AC0Gate (m : ℕ) : Type
  | const (val : Bool) : AC0Gate m
  | input (i : Fin m) : AC0Gate m
  | not (g : ℕ) : AC0Gate m
  | and (gs : List ℕ) : AC0Gate m
  | or (gs : List ℕ) : AC0Gate m

/-- A straight-line unbounded fan-in `AND`/`OR`/`NOT` circuit on `m` input bits. -/
structure AC0Circuit (m : ℕ) where
  /-- Straight-line list of unbounded fan-in gates. -/
  gates : List (AC0Gate m)
  /-- Index of the output gate (out-of-range evaluates to `false`). -/
  output : ℕ

/-- Evaluate a single unbounded fan-in gate given input `x` and previous gate values. -/
def evalAC0Gate {m : ℕ} (x : Fin m → Bool) (prev : List Bool) : AC0Gate m → Bool
  | .const v => v
  | .input i => x i
  | .not g => !(prev.getD g false)
  | .and gs => gs.all (fun g => prev.getD g false)
  | .or gs => gs.any (fun g => prev.getD g false)

/-- Evaluate a straight-line list of unbounded fan-in gates. -/
def evalAC0Gates {m : ℕ} (x : Fin m → Bool) : List (AC0Gate m) → List Bool → List Bool
  | [], acc => acc
  | g :: rest, acc => evalAC0Gates x rest (acc ++ [evalAC0Gate x acc g])

/-- Evaluate an `AC⁰` circuit on input vector `x`. -/
def evalAC0Circuit {m : ℕ} (C : AC0Circuit m) (x : Fin m → Bool) : Bool :=
  (evalAC0Gates x C.gates []).getD C.output false

/-- Depth of a single gate given the depths of preceding gates. -/
def gateDepth {m : ℕ} (prevDepths : List ℕ) : AC0Gate m → ℕ
  | .const _ => 0
  | .input _ => 0
  | .not g => prevDepths.getD g 0 + 1
  | .and gs => gs.foldl (fun acc g => max acc (prevDepths.getD g 0)) 0 + 1
  | .or gs => gs.foldl (fun acc g => max acc (prevDepths.getD g 0)) 0 + 1

/-- Compute the depth list of all gates in a straight-line circuit. -/
def gateDepths {m : ℕ} : List (AC0Gate m) → List ℕ → List ℕ
  | [], acc => acc
  | g :: rest, acc => gateDepths rest (acc ++ [gateDepth acc g])

/-- Circuit depth: maximum depth among all gates (0 for empty circuits). -/
def circuitDepth {m : ℕ} (C : AC0Circuit m) : ℕ :=
  (gateDepths C.gates []).foldl max 0

/-- Fan-in (wire count) of a single gate. -/
def gateFanIn {m : ℕ} : AC0Gate m → ℕ
  | .const _ => 0
  | .input _ => 0
  | .not _ => 1
  | .and gs => gs.length
  | .or gs => gs.length

/-- Total circuit size: number of gates plus total wire count. -/
def circuitSize {m : ℕ} (C : AC0Circuit m) : ℕ :=
  C.gates.length + (C.gates.map gateFanIn).sum

/-- The language accepted by DVPA `A` belongs to non-uniform `AC⁰`: constant depth `d`
and polynomial size `p(n)` for all word lengths `n`. -/
def InAC0 (A : EncDVPA) : Prop :=
  ∃ (d : ℕ) (p : Polynomial ℕ),
    ∀ n : ℕ, ∃ C : AC0Circuit (n * A.alphaSize),
      circuitDepth C ≤ d ∧
      circuitSize C ≤ p.eval n ∧
      ∀ w : List VPLetter,
        w.length = n →
        (∀ l ∈ w, validLetter A l) →
        evalAC0Circuit C (encodeWord A n w) = dvpaAccepts A w

/-- Is it decidable whether the language accepted by a valid deterministic visibly pushdown
automaton belongs to `AC⁰`? (A proof of either this statement or its negation resolves the
problem.) -/
theorem main :
    ∃ f : EncDVPA → Bool,
      Computable f ∧
      ∀ A : EncDVPA,
        ValidDVPA A →
        (f A = true ↔ InAC0 A) := by
  sorry

end OMA.S_vpl_in_ac0_decidable
