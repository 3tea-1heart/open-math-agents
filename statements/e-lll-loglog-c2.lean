-- corrects: e-lll-loglog
import Mathlib

/-!
# Distributed Lovász Local Lemma in O(log log n) rounds

Source: https://arxiv.org/abs/1705.04840
Reference: TCS500 (TCS-6554),
https://github.com/vaclavrozhon/TCS500/blob/b8c7c680650176a0e5b4a613c7f16a5b1df24065/Atlas500/GroupA/More.lean#L79
Credit: @sbkoth

Open problem (Chang–Pettie conjecture): does there exist a constant `c ≥ 2` such that for
every fixed dependency degree `d ≥ 2`, there is a randomized LOCAL algorithm (with unique
`O(log n)`-bit IDs and unbounded local computation/messages) that solves every `n`-event
variable-framework Lovász Local Lemma instance of maximum dependency degree at most `d` and
polynomial criterion `p · d^c < 1/2` in `O(log log n)` rounds with probability at least
`1 - 1/n`?

Conventions:
* `VarLLL n m` specifies `m` independent discrete random variables with finite domains
  `Fin (dom j)` and probability distributions `law j`, plus `n` bad events each depending
  on a duplicate-free list `vars i` of variables via Boolean predicate `bad i`.
* `depGraph I` is the Mathlib `SimpleGraph (Fin n)` connecting distinct events sharing a
  variable.
* The LOCAL model runs synchronously for `T = K * (Nat.log 2 (Nat.log 2 n + 1) + 1)` rounds:
  each node starts with its full local description `LocalInfo` (unique ID in `[0, n^4)`,
  `n`, `d`, scope variable names, domain sizes, probability distributions, bad-event
  predicate, and a private random number `ρ i`, uniform in `[0, 1]`). In `T` rounds a node can
  learn exactly its `T`-hop view, so an algorithm is a function `out` of this view.
  (The algorithm and constant `K` depend on `d`.)
* The random numbers are independent and uniform in `[0, 1]`; one such number carries the same
  randomness as an infinite sequence of fair bits.
* Correctness requires that the nodes' outputs agree on every shared variable and yield a
  global assignment `v` avoiding all bad events simultaneously, with probability at least
  `1 - 1 / n` over uniform `ρ`. The set of successful `ρ` need not be measurable for an arbitrary
  function `out`, so `main` asks for a measurable set `G` of successful `ρ` in the unit cube with
  volume at least `1 - 1 / n`.
* `main` states the affirmative answer. (A proof of either `main` or its negation resolves
  the problem.)

What changed: in the original statement the number `R` of random bits was chosen after the instance
and the IDs, and every node saw a list of `R` bits. The length `R` could encode a good assignment of
the whole instance, so no distributed algorithm was needed. The source of randomness is now fixed
once and for all. Nothing else is changed.
-/

namespace OMA.S_e_lll_loglog_c2

/-- A variable-framework Lovász Local Lemma instance with `n` bad events and `m`
independent discrete random variables. -/
structure VarLLL (n m : ℕ) where
  /-- Domain size of each variable (`≥ 1`). -/
  dom : Fin m → ℕ
  /-- Every variable has a nonempty finite domain. -/
  dom_pos : ∀ j : Fin m, 0 < dom j
  /-- Probability mass function for each variable. -/
  law : (j : Fin m) → Fin (dom j) → ℝ
  /-- All probabilities are nonnegative. -/
  law_nonneg : ∀ (j : Fin m) (v : Fin (dom j)), 0 ≤ law j v
  /-- Each variable's probabilities sum to `1`. -/
  law_sum : ∀ j : Fin m, ∑ v : Fin (dom j), law j v = 1
  /-- Global identifier for each variable. -/
  vname : Fin m → ℕ
  /-- Variable identifiers are distinct. -/
  vname_inj : Function.Injective vname
  /-- Ordered scope of variables on which event `i` depends. -/
  vars : Fin n → List (Fin m)
  /-- Each event's scope has no duplicate variables. -/
  vars_nodup : ∀ i : Fin n, (vars i).Nodup
  /-- Indicator predicate for bad event `i` given its scope's values. -/
  bad : Fin n → List ℕ → Bool

/-- Dependency graph of a variable-LLL instance: distinct events sharing at least one
variable are adjacent. -/
def depGraph {n m : ℕ} (I : VarLLL n m) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ∃ v ∈ I.vars i, v ∈ I.vars j
  symm := ⟨fun _ _ h => ⟨h.1.symm, let ⟨v, h₁, h₂⟩ := h.2; ⟨v, h₂, h₁⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Evaluation of bad event `i` under global assignment `v`. -/
def badFor {n m : ℕ} (I : VarLLL n m) (i : Fin n) (v : (j : Fin m) → Fin (I.dom j)) : Bool :=
  I.bad i ((I.vars i).map (fun j => (v j).val))

/-- Exact probability of bad event `i` under the product distribution. -/
noncomputable def badProb {n m : ℕ} (I : VarLLL n m) (i : Fin n) : ℝ :=
  ∑ v : (j : Fin m) → Fin (I.dom j),
    if badFor I i v then ∏ j : Fin m, I.law j (v j) else 0

/-- Maximum degree of `depGraph I` is at most `d`. -/
def HasMaxDegLE {n m : ℕ} (I : VarLLL n m) (d : ℕ) : Prop :=
  letI := Classical.decRel (depGraph I).Adj
  ∀ i : Fin n, (Finset.univ.filter (fun j : Fin n => (depGraph I).Adj i j)).card ≤ d

/-- Complete initial LOCAL information held by node `i`, including its unique ID, graph
parameters, variable names/domains/laws, bad-event predicate, and private random number. -/
structure LocalInfo where
  /-- Node's unique identifier. -/
  nid : ℕ
  /-- Graph size `n`. -/
  graphSize : ℕ
  /-- Degree bound `d`. -/
  degBound : ℕ
  /-- Global identifiers of variables in this node's scope. -/
  scopeNames : List ℕ
  /-- Domain sizes of variables in this node's scope. -/
  scopeDoms : List ℕ
  /-- Probability mass values for each variable in this node's scope. -/
  scopeLaws : List (ℕ → ℝ)
  /-- Bad-event indicator predicate on scope value lists. -/
  badPred : List ℕ → Bool
  /-- Private random number in `[0, 1]` supplied to this node. -/
  rand : ℝ

/-- Extract the initial `LocalInfo` of node `i` in instance `I`. -/
def initInfo {n m : ℕ} (I : VarLLL n m) (id : Fin n → ℕ) (d : ℕ)
    (ρ : Fin n → ℝ) (i : Fin n) : LocalInfo :=
  { nid := id i
    graphSize := n
    degBound := d
    scopeNames := (I.vars i).map I.vname
    scopeDoms := (I.vars i).map I.dom
    scopeLaws := (I.vars i).map (fun j => fun val =>
      if h : val < I.dom j then I.law j ⟨val, h⟩ else 0)
    badPred := I.bad i
    rand := ρ i }

/-- The `T`-hop LOCAL view of a node, keyed by unique vertex IDs: its own ID, the
`LocalInfo` of every vertex within distance `T`, and the induced edges on that ball. -/
structure LocalView where
  /-- Identifier of the viewing node. -/
  center : ℕ
  /-- Initial local data of each vertex inside the `T`-hop ball (keyed by ID). -/
  info : ℕ → Option LocalInfo
  /-- Adjacency relation restricted to vertices inside the `T`-hop ball (keyed by ID). -/
  adj : ℕ → ℕ → Prop

/-- Extract the exact `T`-hop ball view of node `i` in graph `G`. -/
noncomputable def ballView {n : ℕ} (G : SimpleGraph (Fin n)) (id : Fin n → ℕ)
    (init : Fin n → LocalInfo) (T : ℕ) (i : Fin n) : LocalView :=
  { center := id i
    info := fun x =>
      letI := Classical.dec (∃ j : Fin n, id j = x ∧ G.edist i j ≤ (T : ℕ∞))
      if h : ∃ j : Fin n, id j = x ∧ G.edist i j ≤ (T : ℕ∞) then some (init h.choose)
      else none
    adj := fun x y =>
      ∃ u v : Fin n, id u = x ∧ id v = y ∧
        G.edist i u ≤ (T : ℕ∞) ∧ G.edist i v ≤ (T : ℕ∞) ∧ G.Adj u v }

/-- Is there a randomized LOCAL algorithm solving variable-LLL under a polynomial criterion
`p · d^c < 1/2` in `O(log log n)` rounds with probability at least `1 - 1/n`? (A proof
of either this statement or its negation resolves the problem.) -/
theorem main :
    ∃ c : ℕ, 2 ≤ c ∧
      ∀ d : ℕ, 2 ≤ d →
        ∃ (K : ℕ) (out : LocalView → List ℕ),
          1 ≤ K ∧
          ∀ (n m : ℕ) (I : VarLLL n m) (id : Fin n → ℕ),
            4 ≤ n →
            Function.Injective id →
            (∀ i : Fin n, id i < n ^ 4) →
            HasMaxDegLE I d →
            (∀ i : Fin n, badProb I i * (d : ℝ) ^ c < (1 : ℝ) / 2) →
            let T := K * (Nat.log 2 (Nat.log 2 n + 1) + 1)
            let good : (Fin n → ℝ) → Prop := fun ρ =>
              let view := ballView (depGraph I) id (initInfo I id d ρ) T
              ∃ v : (j : Fin m) → Fin (I.dom j),
                ∀ i : Fin n,
                  badFor I i v = false ∧
                  out (view i) = (I.vars i).map (fun j => (v j).val)
            ∃ G : Set (Fin n → ℝ), MeasurableSet G ∧
              (∀ ρ ∈ G, (∀ i : Fin n, 0 ≤ ρ i ∧ ρ i ≤ 1) ∧ good ρ) ∧
              ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤ MeasureTheory.volume G := by
  sorry

end OMA.S_e_lll_loglog_c2
