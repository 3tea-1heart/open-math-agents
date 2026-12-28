import Mathlib

/-!
# Five counters: is reachability elementary?

Source: https://arxiv.org/abs/2612.10793
Reference: X. Wang, H. Tan (2026), 5-VASS reachability.
Credit: @sbkoth

Open problem: given a 5-dimensional vector addition system with states (5-VASS) with integer
edge updates and two configurations encoded in binary, is reachability decidable in elementary
time (i.e., time bounded by a tower of exponentials of fixed height)?

Conventions:
* A 5-VASS `VASS5` has `numStates : ℕ` control states and a list of transitions
  `edges : List (ℕ × ℕ × (Fin 5 → ℤ))`, each adding a fixed vector in `ℤ⁵` to the five
  counters.
* A configuration `Cfg5 := ℕ × (Fin 5 → ℕ)` keeps all five counters non-negative; a step
  is enabled iff every updated counter remains `≥ 0`.
* Reachability is `Relation.ReflTransGen (VassStep V) src dst`.
* `encInstance` encodes `numStates` in unary (charging all states in input size) and all
  transition endpoints, update vectors, and initial/target counter values in binary.
* Elementary time is formalized using Mathlib's `Turing.TM2ComputableInTime` on a single
  finite-alphabet `TM2` machine (`∀ k, Finite (machine.tm.Γ k)`) with step bound
  `machine.time n ≤ tower h (n + c)` for fixed height `h` and offset `c`. (Notice that
  `tower h (p.eval n) ≤ tower (h + 1) (n + c)` for every polynomial `p`, so this captures
  every elementary time bound.)
* `main` states the affirmative answer (decidable in elementary time). (A proof of either
  `main` or its negation resolves the problem.)
-/

namespace OMA.S_vass5_elementary

/-- A transition edge `(srcState, dstState, delta)` in a 5-dimensional VASS. -/
abbrev Edge5 : Type := ℕ × ℕ × (Fin 5 → ℤ)

/-- A 5-dimensional vector addition system with states (5-VASS). -/
structure VASS5 where
  /-- Number of control states (`0, …, numStates - 1`). -/
  numStates : ℕ
  /-- Transition edges adding fixed integer vectors in `ℤ⁵`. -/
  edges : List Edge5

/-- A configuration `(state, counters)` with five non-negative integer counters. -/
abbrev Cfg5 : Type := ℕ × (Fin 5 → ℕ)

/-- Well-formedness: all state indices are in range `< V.numStates`. -/
def ValidInstance (V : VASS5) (src dst : Cfg5) : Prop :=
  src.1 < V.numStates ∧
  dst.1 < V.numStates ∧
  ∀ e ∈ V.edges, e.1 < V.numStates ∧ e.2.1 < V.numStates

/-- One valid 5-VASS transition step (counters must remain non-negative). -/
def VassStep (V : VASS5) (a b : Cfg5) : Prop :=
  ∃ e ∈ V.edges,
    e.1 = a.1 ∧ e.2.1 = b.1 ∧
    ∀ i : Fin 5, (b.2 i : ℤ) = (a.2 i : ℤ) + e.2.2 i

/-- Reachability between configurations in a 5-VASS. -/
def Reachable (V : VASS5) (src dst : Cfg5) : Prop :=
  Relation.ReflTransGen (VassStep V) src dst

/-- Iterated base-2 exponential tower of height `h` applied to `n`. -/
def tower : ℕ → ℕ → ℕ
  | 0, n => n
  | h + 1, n => 2 ^ tower h n

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting binary encoding of an integer (sign bit plus magnitude). -/
def encInt (z : ℤ) : List Bool :=
  decide (z < 0) :: encNat z.natAbs

/-- Self-delimiting binary encoding of a configuration. -/
def encCfg (c : Cfg5) : List Bool :=
  encNat c.1 ++ (List.ofFn (fun i : Fin 5 => encNat (c.2 i))).flatten

/-- Self-delimiting binary encoding of a transition edge. -/
def encEdge (e : Edge5) : List Bool :=
  encNat e.1 ++ encNat e.2.1 ++ (List.ofFn (fun i : Fin 5 => encInt (e.2.2 i))).flatten

/-- Self-delimiting encoding of a 5-VASS reachability instance, charging `numStates` in
unary and all transition updates and counter values in binary. -/
def encInstance (V : VASS5) (src dst : Cfg5) : List Bool :=
  List.replicate V.numStates true ++ [false] ++
    V.edges.flatMap (fun e => true :: encEdge e) ++ [false] ++
    encCfg src ++ encCfg dst

/-- Is 5-VASS reachability (with numbers in binary) decidable in elementary time (time
bounded by a tower of exponentials of fixed height)? (A proof of either this statement or
its negation resolves the problem.) -/
theorem main :
    ∃ (solve : List Bool → Bool)
      (machine : Turing.TM2ComputableInTime
        (id : List Bool → List Bool) (fun b : Bool => [b]) solve)
      (h c : ℕ),
      (∀ k, Finite (machine.tm.Γ k)) ∧
      (∀ n : ℕ, machine.time n ≤ tower h (n + c)) ∧
      ∀ (V : VASS5) (src dst : Cfg5),
        ValidInstance V src dst →
        (solve (encInstance V src dst) = true ↔ Reachable V src dst) := by
  sorry

end OMA.S_vass5_elementary
