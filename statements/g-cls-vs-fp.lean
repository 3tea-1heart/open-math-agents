import Mathlib

/-!
# CLS versus FP

Source: https://vaclavrozhon.github.io/TCS500/
Reference: TCS500 (TCS-7286); Fearnley–Goldberg–Hollender–Savani (2021),
*The Complexity of Gradient Descent: CLS = PPAD ∩ PLS*, https://arxiv.org/abs/2011.01929
Credit: @sbkoth

Open problem: is `CLS` (continuous local search) contained in `FP` (deterministic
polynomial-time total function problems)?

By Fearnley–Goldberg–Hollender–Savani (2021), `CLS = PPAD ∩ PLS`. Since `EndOfLine`
(Papadimitriou 1994) is `PPAD`-complete and single-neighbor `LocalOpt`
(Johnson–Papadimitriou–Yannakakis 1988) is `PLS`-complete, the disjoint-instance
alternation problem `EitherSolution(EndOfLine, LocalOpt)`—given an `EndOfLine` instance
`(n, S, P)` and a `LocalOpt` instance `(m, N, V)`, output either a valid `EndOfLine`
solution for `(n, S, P)` or a valid `LocalOpt` solution for `(m, N, V)`—is complete for
`PPAD ∩ PLS = CLS`. Therefore `CLS ⊆ FP` holds if and only if
`EitherSolution(EndOfLine, LocalOpt)` is solvable in deterministic polynomial time.

Conventions:
* A multi-output Boolean circuit `BoolCircuit` specifies `inputs : ℕ`, a straight-line list
  of Boolean gates (`const`, `input`, `not`, `and`, `or`; out-of-range references evaluate
  to `false`), and output gate indices `outputs : List ℕ`.
* `bitsToNat` reads a bit list in little-endian binary.
* `hasOutEdge S P x` asserts `S(x) ≠ x ∧ P(S(x)) = x`, and `hasInEdge S P x` asserts
  `P(x) ≠ x ∧ S(P(x)) = x`. An `EndOfLine` solution is either `0^n` (if it is not a pure
  source) or any `x ≠ 0^n` with `hasInEdge ≠ hasOutEdge`. (Total by parity/degree sum.)
* A `LocalOpt` solution is any `y ∈ {0, 1}^m` with `V(N(y)) ≤ V(y)`. (Total by finiteness
  of `{0, 1}^m`.)
* `encInstance` encodes `(n, S, P, m, N, V)` injectively and charges all input bits in unary.
* `PolyTime` is Mathlib's `Turing.TM2ComputableInPolyTime` on `List Bool` with finite stack
  alphabets `∀ k, Finite (machine.tm.Γ k)`.
* `main` states the affirmative answer (`CLS ⊆ FP`). (A proof of either `main` or its
  negation resolves the problem.)
-/

namespace OMA.S_g_cls_vs_fp

/-- A gate in a straight-line Boolean circuit; gate and input references are natural numbers
(out-of-range references evaluate to `false`). -/
inductive Gate : Type
  | const (val : Bool) : Gate
  | input (i : ℕ) : Gate
  | not (g : ℕ) : Gate
  | and (g₁ g₂ : ℕ) : Gate
  | or (g₁ g₂ : ℕ) : Gate

/-- A multi-output straight-line Boolean circuit mapping `inputs` input bits to
`outputs.length` output bits. -/
structure BoolCircuit where
  /-- Number of input bits. -/
  inputs : ℕ
  /-- Straight-line list of Boolean gates. -/
  gates : List Gate
  /-- Gate indices specifying the output bits. -/
  outputs : List ℕ

/-- Evaluate a single gate given input bit list `x` and preceding gate values `prev`. -/
def evalGate (x prev : List Bool) : Gate → Bool
  | .const v => v
  | .input i => x.getD i false
  | .not g => !(prev.getD g false)
  | .and g₁ g₂ => prev.getD g₁ false && prev.getD g₂ false
  | .or g₁ g₂ => prev.getD g₁ false || prev.getD g₂ false

/-- Evaluate a sequence of gates left-to-right, accumulating gate outputs. -/
def evalGates (x : List Bool) : List Gate → List Bool → List Bool
  | [], acc => acc
  | g :: rest, acc => evalGates x rest (acc ++ [evalGate x acc g])

/-- Evaluate circuit `C` on bit list `x`, returning a bit list of length
`C.outputs.length`. -/
def evalCircuit (C : BoolCircuit) (x : List Bool) : List Bool :=
  let vals := evalGates x C.gates []
  C.outputs.map (fun idx => vals.getD idx false)

/-- Interpret a bit list as a natural number in little-endian binary. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: rest => (if b then 1 else 0) + 2 * bitsToNat rest

/-- The all-zeros bit string of length `n`. -/
def zeroVec (n : ℕ) : List Bool :=
  List.replicate n false

/-- Directed edge outgoing from `x` in the `EndOfLine` graph induced by `(S, P)`. -/
def hasOutEdge (S P : BoolCircuit) (x : List Bool) : Prop :=
  let s := evalCircuit S x
  s ≠ x ∧ evalCircuit P s = x

/-- Directed edge incoming to `x` in the `EndOfLine` graph induced by `(S, P)`. -/
def hasInEdge (S P : BoolCircuit) (x : List Bool) : Prop :=
  let p := evalCircuit P x
  p ≠ x ∧ evalCircuit S p = x

/-- Valid solution predicate for the total `EndOfLine` search problem on `{0, 1}^n`. -/
def IsEOLSolution (n : ℕ) (S P : BoolCircuit) (x : List Bool) : Prop :=
  (x = zeroVec n ∧ (hasInEdge S P x ∨ ¬ hasOutEdge S P x)) ∨
  (x ≠ zeroVec n ∧ (hasInEdge S P x ≠ hasOutEdge S P x))

/-- Valid solution predicate for the single-neighbor `LocalOpt` search problem. -/
def IsLocalOptSolution (N V : BoolCircuit) (y : List Bool) : Prop :=
  bitsToNat (evalCircuit V (evalCircuit N y)) ≤ bitsToNat (evalCircuit V y)

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Prefix-free bit encoding of a single gate. -/
def encGate : Gate → List Bool
  | .const v => [false, false, false, v]
  | .input i => [false, false, true] ++ encNat i
  | .not g => [false, true, false] ++ encNat g
  | .and g₁ g₂ => [false, true, true] ++ encNat g₁ ++ encNat g₂
  | .or g₁ g₂ => [true, false, false] ++ encNat g₁ ++ encNat g₂

/-- Self-delimiting binary encoding of a Boolean circuit, charging all input bits in unary. -/
def encCircuit (C : BoolCircuit) : List Bool :=
  List.replicate C.inputs true ++ [false] ++
    C.gates.flatMap (fun g => true :: encGate g) ++ [false] ++
    C.outputs.flatMap (fun idx => true :: encNat idx) ++ [false]

/-- Unambiguous binary encoding of a pair of bit strings. -/
def encPair (a b : List Bool) : List Bool :=
  a.flatMap (fun bit => [true, bit]) ++ [false, false] ++ b

/-- Self-delimiting encoding of a `CLS = PPAD ∩ PLS` alternation instance
`((n, S, P), (m, N, V))`. -/
def encInstance (n m : ℕ) (S P N V : BoolCircuit) : List Bool :=
  encPair
    (encPair (encNat n) (encPair (encCircuit S) (encCircuit P)))
    (encPair (encNat m) (encPair (encCircuit N) (encCircuit V)))

/-- Deterministic polynomial-time computability on Boolean strings via a finite-alphabet TM2
machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Is `CLS ⊆ FP`? Formulated via the `PPAD ∩ PLS`-complete alternation problem
`EitherSolution(EndOfLine, LocalOpt)`. (A proof of either this statement or its negation
resolves the problem.) -/
theorem main :
    ∃ solve : List Bool → List Bool,
      PolyTime solve ∧
      ∀ (n m : ℕ) (S P N V : BoolCircuit),
        S.inputs = n → S.outputs.length = n →
        P.inputs = n → P.outputs.length = n →
        N.inputs = m → N.outputs.length = m →
        V.inputs = m →
        (∃ x : List Bool,
          x.length = n ∧
          solve (encInstance n m S P N V) = false :: x ∧
          IsEOLSolution n S P x) ∨
        (∃ y : List Bool,
          y.length = m ∧
          solve (encInstance n m S P N V) = true :: y ∧
          IsLocalOptSolution N V y) := by
  sorry

end OMA.S_g_cls_vs_fp
