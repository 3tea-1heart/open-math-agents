import Mathlib

/-!
# Freeze-tag: o(log n) approximation in general metrics

Source: https://arxiv.org/abs/cs/0402045
References: TOPP 35 (https://topp.openproblem.net/p35); https://arxiv.org/abs/2509.14357
Credit: @sbkoth

Open problem: in the freeze-tag problem (one awake robot starts at vertex `0` of a finite
metric space on `n` vertices; awake robots move at unit speed and wake sleeping robots upon
contact; minimize the makespan until all robots are awake), is there a deterministic
polynomial-time `o(log n)`-approximation algorithm in general finite metric spaces?

Conventions:
* A finite metric space on `Fin n` with non-negative integer distances `d : Fin n → Fin n → ℕ`
  satisfies `d i i = 0`, symmetry `d i j = d j i`, and the triangle inequality
  `d i k ≤ d i j + d j k`. (By scaling, integer weights capture all finite rational metrics.)
* A wake-up schedule is a list of events `(u, v) : ℕ × ℕ` meaning that awake robot `u` moves
  from its current vertex to sleeping robot `v` and wakes it up at time
  `time u + d (pos u) v`, after which both `u` and `v` are awake at vertex `v` with that
  timestamp. By the triangle inequality and stationarity of sleeping robots, optimal schedules
  always have this form.
* `makespan d sched` is the maximum wake-up/arrival time across all robots.
* `optMakespan d` is the infimum (attained minimum) of `makespan d sched` over all valid
  schedules.
* `PolyTime` uses Mathlib's `Turing.TM2ComputableInPolyTime` with finite stack alphabets
  `∀ k, Finite (machine.tm.Γ k)`.
* `o(log n)` approximation factor is expressed by a function `α : ℕ → ℝ` satisfying
  `Filter.Tendsto (fun n => α n / Real.log n) Filter.atTop (nhds 0)`.
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)
-/

namespace OMA.S_e_topp35_freezetag_metric

/-- Whether `d` is a finite (pseudo)metric on `Fin n` with non-negative integer distances. -/
def IsFiniteMetric {n : ℕ} (d : Fin n → Fin n → ℕ) : Prop :=
  (∀ i : Fin n, d i i = 0) ∧
  (∀ i j : Fin n, d i j = d j i) ∧
  (∀ i j k : Fin n, d i k ≤ d i j + d j k)

/-- State of the robot swarm: current vertex, current time, and awake flag for each robot. -/
structure SwarmState (n : ℕ) where
  pos : Fin n → Fin n
  time : Fin n → ℕ
  awake : Fin n → Bool

/-- Initial swarm state for `n ≥ 1`: robot `0` is awake at vertex `0` at time `0`, and
all other robots are sleeping at their own vertices. -/
def initState (n : ℕ) : SwarmState n where
  pos := id
  time := fun _ => 0
  awake := fun i => decide (i.val = 0)

/-- Apply one wake-up event `(u, v)` if valid (both in range, `u` awake, `v` sleeping). -/
def stepState {n : ℕ} (d : Fin n → Fin n → ℕ) (s : SwarmState n) (e : ℕ × ℕ) :
    Option (SwarmState n) :=
  if hu : e.1 < n then
    if hv : e.2 < n then
      let u : Fin n := ⟨e.1, hu⟩
      let v : Fin n := ⟨e.2, hv⟩
      if s.awake u && !s.awake v then
        let t' := s.time u + d (s.pos u) v
        some {
          pos := fun i => if i = u ∨ i = v then v else s.pos i
          time := fun i => if i = u ∨ i = v then t' else s.time i
          awake := fun i => if i = v then true else s.awake i
        }
      else none
    else none
  else none

/-- Simulate a sequence of wake-up events starting from state `s`. -/
def runSched {n : ℕ} (d : Fin n → Fin n → ℕ) :
    SwarmState n → List (ℕ × ℕ) → Option (SwarmState n)
  | s, [] => some s
  | s, e :: rest => (stepState d s e).bind (fun s' => runSched d s' rest)

/-- A schedule is valid if every event is legal and every robot is awake at the end. -/
def ValidSched {n : ℕ} (d : Fin n → Fin n → ℕ) (sched : List (ℕ × ℕ)) : Prop :=
  ∃ final : SwarmState n,
    runSched d (initState n) sched = some final ∧
    ∀ i : Fin n, final.awake i = true

/-- Makespan of a schedule (0 if invalid or empty). -/
def makespan {n : ℕ} (d : Fin n → Fin n → ℕ) (sched : List (ℕ × ℕ)) : ℕ :=
  match runSched d (initState n) sched with
  | some final => Finset.univ.sup final.time
  | none => 0

/-- Optimal freeze-tag makespan on the finite metric `d`. -/
noncomputable def optMakespan {n : ℕ} (d : Fin n → Fin n → ℕ) : ℕ :=
  sInf {m : ℕ | ∃ sched : List (ℕ × ℕ), ValidSched d sched ∧ makespan d sched = m}

/-- Self-delimiting binary encoding of a natural number. -/
def encNat (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, b]) ++ [false, false]

/-- Self-delimiting encoding of a finite metric `(n, d)`, charging `n` in unary and all
pairwise distances in binary. -/
def encMetric {n : ℕ} (d : Fin n → Fin n → ℕ) : List Bool :=
  List.replicate n true ++ [false] ++
    (List.ofFn (fun i : Fin n =>
      (List.ofFn (fun j : Fin n => encNat (d i j))).flatten)).flatten

/-- Self-delimiting encoding of a wake-up schedule. -/
def encSched (sched : List (ℕ × ℕ)) : List Bool :=
  sched.flatMap (fun e => true :: encNat e.1 ++ encNat e.2) ++ [false]

/-- Deterministic polynomial-time computability on Boolean strings via a finite-alphabet TM2
machine. -/
def PolyTime (f : List Bool → List Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (id : List Bool → List Bool) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- Is there a deterministic polynomial-time `o(log n)`-approximation algorithm for the
freeze-tag problem in general finite metric spaces? (A proof of either this statement or its
negation resolves the problem.) -/
theorem main :
    ∃ (alg : List Bool → List Bool) (α : ℕ → ℝ),
      PolyTime alg ∧
      Filter.Tendsto (fun n : ℕ => α n / Real.log (n : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (d : Fin n → Fin n → ℕ),
        2 ≤ n →
        IsFiniteMetric d →
        ∃ sched : List (ℕ × ℕ),
          alg (encMetric d) = encSched sched ∧
          ValidSched d sched ∧
          (makespan d sched : ℝ) ≤ α n * (optMakespan d : ℝ) := by
  sorry

end OMA.S_e_topp35_freezetag_metric
