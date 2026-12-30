import Mathlib

/-!
# Does EXP have polynomial-size circuits?

Source: https://arxiv.org/abs/2604.25251
Reference: TCS500 (TCS-0020),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/Circuits.lean#L57
Credit: @sbkoth

Open problem: is `EXP ⊄ P/poly`, i.e., does there exist a Boolean language
`L : List Bool → Bool` decidable in deterministic time `2^{poly(n)}` that has no
polynomial-size Boolean circuit family?

Conventions:
* `InExpTime L` uses Mathlib's `Turing.TM2ComputableInTime` on `List Bool → Bool`
  (encoding `b : Bool` as `[b]`) with finite stack alphabets `∀ k, Finite (machine.tm.Γ k)`
  and running time bounded by `2 ^ p.eval n` for some `p : Polynomial ℕ`. (Constant
  multiplicative factors are absorbed into the constant term of `p`.)
* A single-output Boolean circuit `BoolCircuit n` consists of a straight-line list of
  fan-in ≤ 2 gates (`const`, `input`, `not`, `and`, `or`; out-of-range gate references
  evaluate to `false`) and an output gate index `output : ℕ`. Its size is `gates.length`.
* `InPpoly L` asserts that there exists `p : Polynomial ℕ` such that for every input
  length `n : ℕ`, there is a circuit `C : BoolCircuit n` of size `≤ p.eval n` computing
  `L` on all strings of length `n`.
* `main` states the affirmative answer (`EXP ⊄ P/poly`). (A proof of either `main` or its
  negation resolves the problem.)
-/

namespace OMA.S_exp_not_in_ppoly

/-- A gate in a straight-line Boolean circuit on `n` input bits; gate references index into
the list of previously computed gates (out-of-range references evaluate to `false`). -/
inductive Gate (n : ℕ) : Type
  | const (val : Bool) : Gate n
  | input (i : Fin n) : Gate n
  | not (g : ℕ) : Gate n
  | and (g₁ g₂ : ℕ) : Gate n
  | or (g₁ g₂ : ℕ) : Gate n

/-- A single-output straight-line Boolean circuit on `n` input bits. -/
structure BoolCircuit (n : ℕ) where
  /-- Straight-line list of Boolean gates. -/
  gates : List (Gate n)
  /-- Index of the output gate (out-of-range evaluates to `false`). -/
  output : ℕ

/-- Evaluate a single gate given input bits `x` and preceding gate outputs `prev`. -/
def evalGate {n : ℕ} (x : Fin n → Bool) (prev : List Bool) : Gate n → Bool
  | .const v => v
  | .input i => x i
  | .not g => !(prev.getD g false)
  | .and g₁ g₂ => prev.getD g₁ false && prev.getD g₂ false
  | .or g₁ g₂ => prev.getD g₁ false || prev.getD g₂ false

/-- Evaluate a list of gates left-to-right, accumulating gate values. -/
def evalGates {n : ℕ} (x : Fin n → Bool) : List (Gate n) → List Bool → List Bool
  | [], acc => acc
  | g :: rest, acc => evalGates x rest (acc ++ [evalGate x acc g])

/-- Evaluate a single-output Boolean circuit on input vector `x`. -/
def evalCircuit {n : ℕ} (C : BoolCircuit n) (x : Fin n → Bool) : Bool :=
  (evalGates x C.gates []).getD C.output false

/-- A language `L : List Bool → Bool` is in `EXP` iff it is decided by a finite-alphabet
Mathlib `TM2` machine running in time at most `2 ^ p.eval n` for some polynomial `p`. -/
def InExpTime (L : List Bool → Bool) : Prop :=
  ∃ (machine : Turing.TM2ComputableInTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) L)
    (p : Polynomial ℕ),
    (∀ k, Finite (machine.tm.Γ k)) ∧
    ∀ n : ℕ, machine.time n ≤ 2 ^ p.eval n

/-- A language `L : List Bool → Bool` is in `P/poly` iff there is a polynomial `p` and,
for every input length `n`, a Boolean circuit of size at most `p.eval n` computing `L`
on all strings of length `n`. -/
def InPpoly (L : List Bool → Bool) : Prop :=
  ∃ p : Polynomial ℕ,
    ∀ n : ℕ, ∃ C : BoolCircuit n,
      C.gates.length ≤ p.eval n ∧
      ∀ x : Fin n → Bool, evalCircuit C x = L (List.ofFn x)

/-- Does `EXP` contain a language with no polynomial-size circuit family (`EXP ⊄ P/poly`)?
(A proof of either this statement or its negation resolves the problem.) -/
theorem main : ∃ L : List Bool → Bool, InExpTime L ∧ ¬ InPpoly L := by
  sorry

end OMA.S_exp_not_in_ppoly
