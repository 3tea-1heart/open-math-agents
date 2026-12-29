import OMAStatements.S_opg_f_d_versus_f_d_1
import Mathlib

/-!
The finite probability lemmas, lifting construction, switching argument and LK bounds
below are adapted from Anthropic PBC (2026), One More Level of Depth Can Shorten
a Proof Exponentially, note 173 and its Shared dependencies, under CC0 1.0.
https://github.com/anthropics/crypto-notes/tree/main/notes/000173-frege-depth-hierarchy/lean
The last section transfers the bounds to the statement's one-sided calculus.
-/

-- Shared.ProofSystems.CNF
section
/-!
# Literals, clauses and CNFs

The variables range over any type `V`, and an assignment is a function `V → Bool`.
-/
namespace ProofSystems
variable {V : Type}

/-- The literal `(v, b)` says that the variable `v` has the value `b`. -/
abbrev Literal (V : Type) := V × Bool

/-- A disjunction of literals. Its width is its length. -/
abbrev Clause (V : Type) := List (Literal V)

/-- A conjunction of clauses. -/
abbrev CNF (V : Type) := List (Clause V)

/-- Some literal of the clause is true at `x`. -/
def Clause.Holds (C : Clause V) (x : V → Bool) : Prop := ∃ l ∈ C, x l.1 = l.2

/-- Every clause is true at `x`. -/
def CNF.Holds (Φ : CNF V) (x : V → Bool) : Prop := ∀ C ∈ Φ, C.Holds x

def CNF.Satisfiable (Φ : CNF V) : Prop := ∃ x, Φ.Holds x

/-- `Φ` is a `k`-CNF: no clause has more than `k` literals. -/
def CNF.WidthAtMost (Φ : CNF V) (k : Nat) : Prop := ∀ C ∈ Φ, C.length ≤ k

/-- The number of occurrences of literals, so an empty clause costs nothing. The number of clauses is `Φ.length`. -/
def CNF.size (Φ : CNF V) : Nat := (Φ.map List.length).sum

end ProofSystems
end

-- Shared.ProofSystems.Derivation
section
/-!
# Derivations

A proof system is given by a type `Line` and a relation `Infers premises conclusion`. An axiom is inferred from no
premises.
-/
namespace ProofSystems
variable {Line : Type}

/-- A list of lines, newest first, each of which is inferred from earlier ones. A line may serve as a premise any number
of times, so derivations are dag-like. -/
inductive Derivation (Infers : List Line → Line → Prop) : List Line → Prop
  | nil : Derivation Infers []
  | cons {earlier premises line} : Derivation Infers earlier → Infers premises line → premises ⊆ earlier →
      Derivation Infers (line :: earlier)

/-- The premises can be chosen so that every path from lines to their premises has at most `h` edges. -/
def HeightAtMost (Infers : List Line → Line → Prop) (lines : List Line) (h : Nat) : Prop :=
  ∃ level : Line → Nat, ∀ line ∈ lines, level line ≤ h ∧
    ∃ premises, Infers premises line ∧ ∀ p ∈ premises, p ∈ lines ∧ level p < level line

end ProofSystems
end

-- DepthHierarchy.Definitions.SequentCalculus
section
/-!
# The sequent calculus, with a limit on depth

This is the one-sided (Tait-style) calculus LK of Section 11.1, with gates of unbounded fan-in. A `Derivation` is dag-like: a
line may be used as a premise any number of times. Lists stand for the paper's finite sets.
-/
namespace DepthHierarchy
open ProofSystems
variable {V : Type}

/-- The negation of a literal. -/
def negate (l : Literal V) : Literal V := (l.1, !l.2)

namespace LK

inductive Formula (V : Type)
  | lit (l : Literal V)
  | or (Θ : List (Formula V))
  | and (Θ : List (Formula V))

/-- Negation, by De Morgan's laws. -/
def Formula.neg : Formula V → Formula V
  | .lit l => .lit (negate l)
  | .or Θ => .and (Θ.map neg)
  | .and Θ => .or (Θ.map neg)

/-- The number of occurrences of literals and gates. -/
def Formula.size : Formula V → ℕ
  | .lit _ => 1
  | .or Θ | .and Θ => (Θ.map size).sum + 1

/-- The formulas of `LK_d` have at most `d` levels of gates. So `LK_0` is resolution. -/
inductive Depth : ℕ → Formula V → Prop
  | lit {d} (l) : Depth d (.lit l)
  | or {d Θ} : (∀ θ ∈ Θ, Depth d θ) → Depth (d + 1) (.or Θ)
  | and {d Θ} : (∀ θ ∈ Θ, Depth d θ) → Depth (d + 1) (.and Θ)

/-- The formulas of `LK_{d,k}` have at most `d` levels of gates above a bottom level whose gates have at most `k` inputs. -/
inductive DepthFanIn : (d k : ℕ) → Formula V → Prop
  | lit {d k} (l) : DepthFanIn d k (.lit l)
  | bottomOr {d k} {ls : List (Literal V)} : ls.length ≤ k → DepthFanIn d k (.or (ls.map .lit))
  | bottomAnd {d k} {ls : List (Literal V)} : ls.length ≤ k → DepthFanIn d k (.and (ls.map .lit))
  | or {d k Θ} : (∀ θ ∈ Θ, DepthFanIn d k θ) → DepthFanIn (d + 1) k (.or Θ)
  | and {d k Θ} : (∀ θ ∈ Θ, DepthFanIn d k θ) → DepthFanIn (d + 1) k (.and Θ)

/-- A line is read as the disjunction of its formulas. -/
abbrev Line (V : Type) := List (Formula V)

/-- `Infers τ premises conclusion`: the clauses of `τ`, the logical axioms and the four rules. Weakening also reorders a line
and removes repetitions. -/
inductive Infers (τ : CNF V) : List (Line V) → Line V → Prop
  | clause {C} : C ∈ τ → Infers τ [] (C.map .lit)
  | excludedMiddle (y : V) : Infers τ [] [.lit (y, true), .lit (y, false)]
  | weaken {Γ Δ} : Γ ⊆ Δ → Infers τ [Γ] Δ
  | cut (φ Γ) : Infers τ [φ :: Γ, φ.neg :: Γ] Γ
  | or {θ Θ} (Γ) : θ ∈ Θ → Infers τ [θ :: Γ] (.or Θ :: Γ)
  | and (Θ Γ) : Infers τ (Θ.map (· :: Γ)) (.and Θ :: Γ)

/-- A derivation of the empty line from `τ`, in which all formulas are `Allowed`. -/
structure Refutation (Allowed : Formula V → Prop) (τ : CNF V) (lines : List (Line V)) : Prop where
  derivation : Derivation (Infers τ) lines
  empty : [] ∈ lines
  allowed : ∀ Γ ∈ lines, ∀ φ ∈ Γ, Allowed φ

/-- One more than the number of literals and gates in the line. -/
def Line.size (Γ : Line V) : ℕ := (Γ.map Formula.size).sum + 1

/-- The size of a derivation. -/
def size (lines : List (Line V)) : ℕ := (lines.map Line.size).sum

end LK
end DepthHierarchy
end

-- DepthHierarchy.Formulas.ThreeCNF
section
/-!
# 3-CNFs with named variables and clauses

The proofs work with meaningful names. Only at the end are the variables replaced by numbers.
-/
namespace DepthHierarchy
open ProofSystems
variable {V W : Type}

@[simp] theorem negate_mk (v : V) (b : Bool) : negate (v, b) = (v, !b) := rfl
@[simp] theorem negate_fst (l : Literal V) : (negate l).1 = l.1 := rfl
@[simp] theorem negate_snd (l : Literal V) : (negate l).2 = !l.2 := rfl
@[simp] theorem negate_negate (l : Literal V) : negate (negate l) = l := by simp [negate]

/-- Every clause has exactly three literals. A shorter one is written by repeating its last literal. -/
structure ThreeCNF where
  Var : Type
  Clause : Type
  [finiteVar : Finite Var]
  [finiteClause : Finite Clause]
  lit : Clause → Fin 3 → Literal Var

instance (τ : ThreeCNF) : Finite τ.Var := τ.finiteVar
instance (τ : ThreeCNF) : Finite τ.Clause := τ.finiteClause

namespace ThreeCNF
variable (τ : ThreeCNF)

def clause (c : τ.Clause) : ProofSystems.Clause τ.Var := [τ.lit c 0, τ.lit c 1, τ.lit c 2]

/-- The list of the clauses, in some order. -/
noncomputable def toCNF : CNF τ.Var := (Fintype.ofFinite τ.Clause).elems.toList.map τ.clause

variable {τ}

theorem mem_toCNF {C} : C ∈ τ.toCNF ↔ ∃ c, τ.clause c = C := by
  simp [toCNF, (Fintype.ofFinite τ.Clause).complete]

theorem clause_mem (c : τ.Clause) : τ.clause c ∈ τ.toCNF := mem_toCNF.2 ⟨c, rfl⟩

theorem mem_clause {c : τ.Clause} {l} : l ∈ τ.clause c ↔ ∃ j, τ.lit c j = l := by
  simp [clause, Fin.exists_fin_succ, eq_comm]

/-- `Φ` consists of the clauses of `τ`, with each variable `v` renamed to `name v`. -/
structure Renamed (τ : ThreeCNF) (name : τ.Var → W) (Φ : CNF W) : Prop where
  injective : Function.Injective name
  mem_iff : ∀ C, C ∈ Φ ↔ ∃ c, (τ.clause c).map (fun l => (name l.1, l.2)) = C

end ThreeCNF

/-- The `m + 2` short clauses into which a clause of `m` literals is split. -/
inductive Piece (m : ℕ)
  | first | step (j : Fin m) | last

instance {m : ℕ} : Finite (Piece m) := .of_equiv _ (proxy_equiv% _)

/-- The clause `ℓ 0 ∨ … ∨ ℓ (m-1)`, split with the help of variables `e j` that mean "one of the first `j` literals is true". -/
def split {m : ℕ} (e : Fin (m + 1) → V) (ℓ : Fin m → Literal V) : Piece m → Fin 3 → Literal V
  | .first => fun _ => (e 0, false)
  | .step j => ![(e j.castSucc, true), ℓ j, (e j.succ, false)]
  | .last => fun _ => (e (Fin.last m), true)

end DepthHierarchy
end

-- DepthHierarchy.Sequents
section
/-!
# Elementary facts about the sequent calculus

Negation, size, and the inclusions `LK_d ⊆ LK_{d,1} ⊆ LK_{d,2} ⊆ … ⊆ LK_{d+1}`.
-/
namespace DepthHierarchy.LK
open ProofSystems
variable {V : Type} {φ θ : Formula V} {Θ : List (Formula V)} {d d' k k' : ℕ}

namespace Formula

theorem induction {motive : Formula V → Prop} (lit : ∀ l, motive (.lit l))
    (or : ∀ Θ, (∀ θ ∈ Θ, motive θ) → motive (.or Θ)) (and : ∀ Θ, (∀ θ ∈ Θ, motive θ) → motive (.and Θ))
    (φ : Formula V) : motive φ :=
  Formula.rec (motive_1 := motive) (motive_2 := fun Θ => ∀ θ ∈ Θ, motive θ) lit or and (by simp)
    (fun _ _ h₁ h₂ => List.forall_mem_cons.2 ⟨h₁, h₂⟩) φ

@[simp] theorem neg_lit (l : Literal V) : (lit l).neg = lit (negate l) := by rw [neg]
@[simp] theorem neg_or (Θ : List (Formula V)) : (or Θ).neg = and (Θ.map neg) := by rw [neg]
@[simp] theorem neg_and (Θ : List (Formula V)) : (and Θ).neg = or (Θ.map neg) := by rw [neg]

@[simp] theorem size_lit (l : Literal V) : (lit l).size = 1 := by rw [size]
@[simp] theorem size_or (Θ : List (Formula V)) : (or Θ).size = (Θ.map size).sum + 1 := by rw [size]
@[simp] theorem size_and (Θ : List (Formula V)) : (and Θ).size = (Θ.map size).sum + 1 := by rw [size]

@[simp] theorem neg_neg (φ : Formula V) : φ.neg.neg = φ := by
  induction φ using Formula.induction with
  | lit l => simp
  | or Θ ih | and Θ ih => simpa using List.map_congr_left (f := neg ∘ neg) (g := id) ih

@[simp] theorem neg_comp_neg : neg ∘ neg = (id : Formula V → Formula V) := funext neg_neg

@[simp] theorem size_neg (φ : Formula V) : φ.neg.size = φ.size := by
  induction φ using Formula.induction with
  | lit l => simp
  | or Θ ih | and Θ ih => simp [List.map_congr_left (f := size ∘ neg) (g := size) ih]

theorem size_pos (φ : Formula V) : 0 < φ.size := by cases φ <;> simp

end Formula

namespace Line

@[simp] theorem size_nil : Line.size ([] : Line V) = 1 := rfl

@[simp] theorem size_cons (φ : Formula V) (Γ : Line V) : Line.size (φ :: Γ) = φ.size + Line.size Γ := by
  simp [Line.size, Nat.add_assoc]

theorem size_append (Γ Δ : Line V) : Line.size (Γ ++ Δ) + 1 = Line.size Γ + Line.size Δ := by
  simp only [Line.size, List.map_append, List.sum_append]; omega

theorem size_lt_of_mem {Γ : Line V} (h : φ ∈ Γ) : φ.size < Line.size Γ :=
  Nat.lt_succ_of_le (List.le_sum_of_mem (List.mem_map_of_mem h))

theorem length_lt_size (Γ : Line V) : Γ.length < Line.size Γ := by
  simpa [Line.size] using List.length_le_sum_of_one_le (Γ.map Formula.size) (List.forall_mem_map.2 fun φ _ => φ.size_pos)

end Line

theorem length_le_size (lines : List (Line V)) : lines.length ≤ size lines := by
  simpa [size] using List.length_le_sum_of_one_le (lines.map Line.size) (List.forall_mem_map.2 fun _ _ => Nat.succ_pos _)

theorem size_le_of_mem {lines : List (Line V)} {Γ} (h : Γ ∈ lines) : Line.size Γ ≤ size lines :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

theorem Depth.mono (h : Depth d φ) (hd : d ≤ d') : Depth d' φ := by
  induction h generalizing d' with
  | lit l => exact .lit l
  | or _ ih => obtain _ | d' := d'; omega; exact .or fun θ hθ => ih θ hθ (by omega)
  | and _ ih => obtain _ | d' := d'; omega; exact .and fun θ hθ => ih θ hθ (by omega)

theorem Depth.neg (h : Depth d φ) : Depth d φ.neg := by
  induction h with
  | lit l => rw [Formula.neg_lit]; exact .lit _
  | or _ ih => rw [Formula.neg_or]; exact .and (List.forall_mem_map.2 ih)
  | and _ ih => rw [Formula.neg_and]; exact .or (List.forall_mem_map.2 ih)

theorem DepthFanIn.mono (h : DepthFanIn d k φ) (hd : d ≤ d') (hk : k ≤ k') : DepthFanIn d' k' φ := by
  induction h generalizing d' with
  | lit l => exact .lit l
  | bottomOr h => exact .bottomOr (h.trans hk)
  | bottomAnd h => exact .bottomAnd (h.trans hk)
  | or _ ih => obtain _ | d' := d'; omega; exact .or fun θ hθ => ih θ hθ (by omega) hk
  | and _ ih => obtain _ | d' := d'; omega; exact .and fun θ hθ => ih θ hθ (by omega) hk

theorem map_neg_map_lit (ls : List (Literal V)) : (ls.map Formula.lit).map Formula.neg = (ls.map negate).map .lit := by
  simp

theorem DepthFanIn.neg (h : DepthFanIn d k φ) : DepthFanIn d k φ.neg := by
  induction h with
  | lit l => rw [Formula.neg_lit]; exact .lit _
  | bottomOr h => rw [Formula.neg_or, map_neg_map_lit]; exact .bottomAnd (by simpa using h)
  | bottomAnd h => rw [Formula.neg_and, map_neg_map_lit]; exact .bottomOr (by simpa using h)
  | or _ ih => rw [Formula.neg_or]; exact .and (List.forall_mem_map.2 ih)
  | and _ ih => rw [Formula.neg_and]; exact .or (List.forall_mem_map.2 ih)

/-- `LK_d ⊆ LK_{d,k}`. -/
theorem Depth.depthFanIn (h : Depth d φ) : DepthFanIn d k φ := by
  induction h with
  | lit l => exact .lit l
  | or _ ih => exact .or ih
  | and _ ih => exact .and ih

/-- `LK_{d,k} ⊆ LK_{d+1}`. -/
theorem DepthFanIn.depth (h : DepthFanIn d k φ) : Depth (d + 1) φ := by
  induction h with
  | lit l => exact .lit l
  | bottomOr => exact .or (List.forall_mem_map.2 fun l _ => .lit l)
  | bottomAnd => exact .and (List.forall_mem_map.2 fun l _ => .lit l)
  | or _ ih => exact .or ih
  | and _ ih => exact .and ih

theorem Depth.of_or (h : Depth d (.or Θ)) (hθ : θ ∈ Θ) : Depth d θ := by
  cases h with | or h => exact (h θ hθ).mono (Nat.le_succ _)

theorem Depth.of_and (h : Depth d (.and Θ)) (hθ : θ ∈ Θ) : Depth d θ := by
  cases h with | and h => exact (h θ hθ).mono (Nat.le_succ _)

theorem DepthFanIn.of_or (h : DepthFanIn d k (.or Θ)) (hθ : θ ∈ Θ) : DepthFanIn d k θ := by
  cases h with
  | bottomOr => obtain ⟨l, -, rfl⟩ := List.mem_map.1 hθ; exact .lit l
  | or h => exact (h θ hθ).mono (Nat.le_succ _) le_rfl

theorem DepthFanIn.of_and (h : DepthFanIn d k (.and Θ)) (hθ : θ ∈ Θ) : DepthFanIn d k θ := by
  cases h with
  | bottomAnd => obtain ⟨l, -, rfl⟩ := List.mem_map.1 hθ; exact .lit l
  | and h => exact (h θ hθ).mono (Nat.le_succ _) le_rfl

theorem Refutation.mono {A A' : Formula V → Prop} {τ : CNF V} {lines} (h : Refutation A τ lines) (hA : ∀ φ, A φ → A' φ) :
    Refutation A' τ lines :=
  ⟨h.derivation, h.empty, fun Γ hΓ φ hφ => hA φ (h.allowed Γ hΓ φ hφ)⟩

end DepthHierarchy.LK
end

-- Shared.Complexity.Definitions.DecisionTree
section
/-!
# Decision trees, DNFs and restrictions

This file uses only core Lean.
-/

namespace Complexity

variable {ι β : Type}

/-- A tree that reads bits indexed by `ι` and has results in `β` at its leaves. -/
inductive DecisionTree (ι β : Type)
  | leaf (b : β)
  | query (i : ι) (next : Bool → DecisionTree ι β)

namespace DecisionTree

def eval : DecisionTree ι β → (ι → Bool) → β
  | leaf b, _ => b
  | query i next, x => (next (x i)).eval x

/-- The largest number of queries on a path. -/
def depth : DecisionTree ι β → Nat
  | leaf _ => 0
  | query _ next => max (next false).depth (next true).depth + 1

/-- The number of leaves. -/
def size : DecisionTree ι β → Nat
  | leaf _ => 1
  | query _ next => (next false).size + (next true).size

end DecisionTree

/-- A decision tree of depth at most `d` computes `f`. -/
def HasDecisionTree (f : (ι → Bool) → β) (d : Nat) : Prop := ∃ T : DecisionTree ι β, T.depth ≤ d ∧ T.eval = f

/-- An OR of terms. A term is an AND of literals, and the literal `(i, b)` says that the variable `i` has the value `b`. -/
abbrev DNF (ι : Type) := List (List (ι × Bool))

def DNF.eval (F : DNF ι) (x : ι → Bool) : Bool := F.any fun T => T.all fun l => x l.1 == l.2

/-- No term has more than `w` literals. -/
def DNF.WidthAtMost (F : DNF ι) (w : Nat) : Prop := ∀ T ∈ F, T.length ≤ w

/-- A restriction fixes some variables and leaves the others free (`none`). -/
abbrev Restriction (ι : Type) := ι → Option Bool

/-- The input that agrees with `ρ` on the fixed variables and with `x` on the free ones. -/
def Restriction.fill (ρ : Restriction ι) (x : ι → Bool) : ι → Bool := fun i => (ρ i).getD (x i)

end Complexity
end

-- Shared.Complexity.Boolean.DecisionTree
section
/-! # Basic facts about decision trees and restrictions -/

noncomputable section

namespace Complexity

open Function

variable {ι κ β γ : Type}

namespace DecisionTree

theorem size_le_two_pow_depth (T : DecisionTree ι β) : T.size ≤ 2 ^ T.depth := by
  induction T with
  | leaf => exact le_rfl
  | query _ next ih =>
    have := (ih false).trans (Nat.pow_le_pow_right Nat.two_pos (le_max_left _ (next true).depth))
    have := (ih true).trans (Nat.pow_le_pow_right Nat.two_pos (le_max_right (next false).depth _))
    simp only [size, depth, Nat.pow_succ]
    omega

theorem depth_next_lt (i : ι) (next : Bool → DecisionTree ι β) (b : Bool) : (next b).depth < (query i next).depth := by
  cases b <;> simp only [depth] <;> omega

end DecisionTree

namespace HasDecisionTree

variable {f g : (ι → Bool) → β} {d e : ℕ}

theorem mono (h : HasDecisionTree f d) (le : d ≤ e) : HasDecisionTree f e := h.imp fun _ h => h.imp_left (·.trans le)
theorem congr (h : HasDecisionTree f d) (eq : ∀ x, g x = f x) : HasDecisionTree g d := (funext eq : g = f) ▸ h
theorem const (b : β) : HasDecisionTree (fun _ : ι → Bool => b) d := ⟨.leaf b, Nat.zero_le _, rfl⟩

theorem query (i : ι) {f : Bool → (ι → Bool) → β} (h : ∀ b, HasDecisionTree (f b) d) :
    HasDecisionTree (fun x => f (x i) x) (d + 1) := by
  choose T depth eval using h
  exact ⟨.query i T, Nat.succ_le_succ (max_le (depth _) (depth _)), funext fun x => congrFun (eval _) x⟩

theorem input (i : ι) : HasDecisionTree (fun x => x i) 1 := query i (f := fun b _ => b) const

/-- Induction on the depth. -/
theorem induction (h : HasDecisionTree f d) {P : ℕ → ((ι → Bool) → β) → Prop} (leaf : ∀ d b, P d fun _ => b)
    (query : ∀ d i (f : Bool → (ι → Bool) → β), (∀ b, P d (f b)) → P (d + 1) fun x => f (x i) x) : P d f := by
  obtain ⟨T, depth, rfl⟩ := h
  induction T generalizing d with
  | leaf b => exact leaf d b
  | query i next ih =>
    have lt (b) := (DecisionTree.depth_next_lt i next b).trans_le depth
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := lt true; omega⟩
    exact query d i (fun b => (next b).eval) fun b => ih b (Nat.le_of_lt_succ (lt b))

/-- One tree is followed by another, which may depend on the result of the first. -/
theorem bind (h : HasDecisionTree f d) {g : β → (ι → Bool) → γ} (hg : ∀ b, HasDecisionTree (g b) e) :
    HasDecisionTree (fun x => g (f x) x) (d + e) :=
  h.induction (P := fun d f => HasDecisionTree (fun x => g (f x) x) (d + e)) (fun _ b => (hg b).mono (by omega))
    fun _ i _ ih => (query i ih).mono (by omega)

theorem map (h : HasDecisionTree f d) (φ : β → γ) : HasDecisionTree (fun x => φ (f x)) d :=
  h.bind (e := 0) fun b => const (φ b)

/-- Under composition depths multiply. -/
theorem comp (h : HasDecisionTree f d) {G : (κ → Bool) → ι → Bool} (hG : ∀ i, HasDecisionTree (fun x => G x i) e) :
    HasDecisionTree (fun x => f (G x)) (d * e) :=
  h.induction (P := fun d f => HasDecisionTree (fun x => f (G x)) (d * e)) (fun _ => const)
    fun _ i _ ih => ((hG i).bind ih).mono (le_of_eq (by ring))

theorem restrict (h : HasDecisionTree f d) (ρ : Restriction ι) : HasDecisionTree (fun x => f (ρ.fill x)) d := by
  refine (h.comp (e := 1) fun i => ?_).mono (by omega)
  unfold Restriction.fill
  cases ρ i
  exacts [input i, const _]

/-- A function of the variables in `S` is computed by reading them all. -/
theorem of_dependsOn (S : Finset ι) (h : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : HasDecisionTree f S.card := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => exact (const (f fun _ => false)).congr fun x => h _ _ (by simp)
  | insert i S new ih =>
    rw [Finset.card_insert_of_notMem new]
    refine (query i (f := fun b x => f (update x i b)) fun b => ih fun x y same => h _ _ fun j hj => ?_).congr (by simp)
    by_cases e : j = i <;> simp_all

/-- Every input has a certificate of at most `d` bits. -/
theorem exists_certificate (h : HasDecisionTree f d) (x : ι → Bool) :
    ∃ S : Finset ι, S.card ≤ d ∧ ∀ y, (∀ i ∈ S, y i = x i) → f y = f x := by
  classical
  refine h.induction (P := fun d f => ∃ S : Finset ι, S.card ≤ d ∧ ∀ y, (∀ i ∈ S, y i = x i) → f y = f x)
    (fun _ _ => ⟨∅, by simp⟩) fun d i f ih => ?_
  obtain ⟨S, card, hS⟩ := ih (x i)
  refine ⟨insert i S, (Finset.card_insert_le _ _).trans (by omega), fun y same => ?_⟩
  rw [Finset.forall_mem_insert] at same
  simpa only [same.1] using hS y same.2

/-- The accepting paths form a DNF of width `d` with at most `2 ^ d` terms. -/
theorem exists_dnf {f : (ι → Bool) → Bool} (h : HasDecisionTree f d) :
    ∃ F : DNF ι, F.WidthAtMost d ∧ F.length ≤ 2 ^ d ∧ ∀ x, F.eval x = f x := by
  refine h.induction (P := fun d f => ∃ F : DNF ι, F.WidthAtMost d ∧ F.length ≤ 2 ^ d ∧ ∀ x, F.eval x = f x) ?_ fun d i f ih => ?_
  · rintro d (_ | _)
    exacts [⟨[], nofun, Nat.zero_le _, fun _ => rfl⟩, ⟨[[]], by simp [DNF.WidthAtMost], Nat.one_le_two_pow, fun _ => rfl⟩]
  choose F width length eval using ih
  refine ⟨(F false).map ((i, false) :: ·) ++ (F true).map ((i, true) :: ·), fun T hT => ?_, ?_, fun x => ?_⟩
  · rcases List.mem_append.1 hT with hT | hT <;> obtain ⟨T, mem, rfl⟩ := List.mem_map.1 hT <;>
      exact Nat.succ_le_succ (width _ T mem)
  · have := length true
    have := length false
    simp only [List.length_append, List.length_map]
    omega
  · cases e : x i <;> simp [← eval, DNF.eval, comp_def, e]

end HasDecisionTree

namespace Restriction

/-- First `ρ`, and then `σ` on the variables that are still free. -/
def andThen (ρ σ : Restriction ι) : Restriction ι := fun i => (ρ i).or (σ i)

@[simp] theorem fill_andThen (ρ σ : Restriction ι) (x : ι → Bool) : (ρ.andThen σ).fill x = ρ.fill (σ.fill x) :=
  funext fun i => by simp only [fill, andThen]; cases ρ i <;> rfl

theorem fill_of_some {ρ : Restriction ι} {i : ι} {b : Bool} (h : ρ i = some b) (x : ι → Bool) : ρ.fill x i = b := by
  simp [fill, h]

theorem fill_of_none {ρ : Restriction ι} {i : ι} (h : ρ i = none) (x : ι → Bool) : ρ.fill x i = x i := by simp [fill, h]

theorem fill_update [DecidableEq ι] {ρ : Restriction ι} {i : ι} (h : ρ i = none) (x : ι → Bool) :
    fill (update ρ i (some (x i))) x = ρ.fill x :=
  funext fun j => by by_cases e : j = i <;> simp [fill, e, h]

end Restriction

end Complexity


end
end

-- DepthHierarchy.Trees
section
/-!
# Partial assignments, decision trees and projections (Sections 10 and 11.2)

A partial assignment is the set of the literals that it makes true.
-/
namespace DepthHierarchy
open ProofSystems Complexity
variable {U V W G β : Type}

/-- `π` gives no variable both values, and falsifies no clause of `τ`. -/
structure LocallyConsistent (τ : CNF V) (π : Set (Literal V)) : Prop where
  one_value : ∀ l ∈ π, negate l ∉ π
  safe : ∀ C ∈ τ, ∃ l ∈ C, negate l ∉ π

theorem LocallyConsistent.subset {τ : CNF V} {π π'} (h : LocallyConsistent τ π') (hs : π ⊆ π') : LocallyConsistent τ π where
  one_value l hl hn := h.one_value l (hs hl) (hs hn)
  safe C hC := (h.safe C hC).imp fun _ hl => ⟨hl.1, fun hn => hl.2 (hs hn)⟩

theorem LocallyConsistent.unique {τ : CNF V} {π} (h : LocallyConsistent τ π) {y b c} (hb : (y, b) ∈ π) (hc : (y, c) ∈ π) :
    b = c := by
  have := h.one_value _ hb
  cases b <;> cases c <;> simp_all

/-! ## Decision trees -/

/-- `T(π) = b`: the answers in `π` lead to a leaf with the label `b`. -/
def Reaches : DecisionTree V β → Set (Literal V) → β → Prop
  | .leaf a, _, b => a = b
  | .query y next, π, b => ∃ c, (y, c) ∈ π ∧ Reaches (next c) π b

theorem Reaches.mono {T : DecisionTree V β} {π π' b} (h : Reaches T π b) (hs : π ⊆ π') : Reaches T π' b := by
  induction T with
  | leaf a => exact h
  | query y next ih => exact h.imp fun c hc => ⟨hs hc.1, ih c hc.2⟩

theorem Reaches.unique {τ : CNF V} {T : DecisionTree V β} {π a b} (hπ : LocallyConsistent τ π) (ha : Reaches T π a)
    (hb : Reaches T π b) : a = b := by
  induction T with
  | leaf x => exact ha.symm.trans hb
  | query y next ih =>
    obtain ⟨c, hc, ha⟩ := ha
    obtain ⟨c', hc', hb⟩ := hb
    cases hπ.unique hc hc'
    exact ih c ha hb

/-- Whenever `T` has a value on a locally consistent `π`, that value tells whether `π` has the property `P`. If `P` is
"satisfies a term of `G`", this says that `T` locally represents `G` (Definition 14.1). -/
def LocallyDecides (τ : CNF V) (T : DecisionTree V Bool) (P : Set (Literal V) → Prop) : Prop :=
  ∀ π, LocallyConsistent τ π → ∀ b, Reaches T π b → (b = true ↔ P π)

/-- `P` is the property of satisfying a term of a `k`-DNF: whenever it holds, at most `k` literals are the reason. -/
def Narrow (k : ℕ) (P : Set (Literal V) → Prop) : Prop :=
  ∀ π, P π → ∃ t : List (Literal V), t.length ≤ k ∧ (∀ l ∈ t, l ∈ π) ∧ ∀ π', (∀ l ∈ t, l ∈ π') → P π'

theorem Narrow.mono {k k'} {P : Set (Literal V) → Prop} (h : Narrow k P) (hk : k ≤ k') : Narrow k' P :=
  fun π hπ => (h π hπ).imp fun _ ht => ⟨ht.1.trans hk, ht.2⟩

/-- A tree is a DNF whose terms are its branches. -/
theorem narrow_reaches (T : DecisionTree V β) (b : β) : Narrow T.depth (Reaches T · b) := by
  induction T with
  | leaf a => exact fun π h => ⟨[], le_rfl, by simp, fun _ _ => h⟩
  | query y next ih =>
    rintro π ⟨c, hc, h⟩
    obtain ⟨t, short, sub, enough⟩ := ih c π h
    exact ⟨(y, c) :: t, short.trans_lt (DecisionTree.depth_next_lt y next c), List.forall_mem_cons.2 ⟨hc, sub⟩,
      fun π' h' => ⟨c, h' _ (.head _), enough π' fun l hl => h' l (.tail _ hl)⟩⟩

/-- What a family of trees has found out on `π`. -/
def known (T : G → DecisionTree V Bool) (π : Set (Literal V)) : Set (Literal G) := {l | Reaches (T l.1) π l.2}

/-- A `w`-DNF of trees of height `k` is a `wk`-DNF. -/
theorem Narrow.comp_known {w k} {P : Set (Literal G) → Prop} (h : Narrow w P) {T : G → DecisionTree V Bool}
    (hT : ∀ g, (T g).depth ≤ k) : Narrow (w * k) fun π => P (known T π) := by
  intro π hπ
  obtain ⟨t, short, sub, enough⟩ := h _ hπ
  suffices ∃ u : List (Literal V), u.length ≤ t.length * k ∧ (∀ l ∈ u, l ∈ π) ∧
      ∀ π', (∀ l ∈ u, l ∈ π') → ∀ l ∈ t, l ∈ known T π' by
    obtain ⟨u, h₁, h₂, h₃⟩ := this
    exact ⟨u, h₁.trans (Nat.mul_le_mul_right k short), h₂, fun π' h' => enough _ (h₃ π' h')⟩
  clear short enough
  induction t with
  | nil => exact ⟨[], by simp⟩
  | cons l t ih =>
    obtain ⟨hl, ht⟩ := List.forall_mem_cons.1 sub
    obtain ⟨u, u₁, u₂, u₃⟩ := ih ht
    obtain ⟨v, v₁, v₂, v₃⟩ := narrow_reaches (T l.1) l.2 π hl
    refine ⟨v ++ u, ?_, List.forall_mem_append.2 ⟨v₂, u₂⟩, fun π' h' => ?_⟩
    · have := hT l.1
      rw [List.length_append, List.length_cons, Nat.succ_mul]; omega
    · obtain ⟨hv, hu⟩ := List.forall_mem_append.1 h'
      exact List.forall_mem_cons.2 ⟨v₃ π' hv, u₃ π' hu⟩

/-! ## Projections -/

/-- What a projection substitutes for a variable. -/
inductive Image (V : Type)
  | const (b : Bool)
  | lit (l : Literal V)

/-- `π` gives the constant or literal the value `b`. -/
def Image.Is (π : Set (Literal V)) : Image V → Bool → Prop
  | .const c, b => c = b
  | .lit l, b => (l.1, l.2 == b) ∈ π

abbrev Projection (W V : Type) := W → Image V

namespace Projection

/-- The partial assignment `π ∘ ρ`. -/
def pull (ρ : Projection W V) (π : Set (Literal V)) : Set (Literal W) := {l | (ρ l.1).Is π l.2}

theorem mem_pull {ρ : Projection W V} {π l} : l ∈ ρ.pull π ↔ (ρ l.1).Is π l.2 := Iff.rfl

theorem pull_mono (ρ : Projection W V) {π π'} (h : π ⊆ π') : ρ.pull π ⊆ ρ.pull π' := by
  intro l
  rw [mem_pull, mem_pull]
  cases ρ l.1 with
  | const c => exact id
  | lit l => exact fun hl => h hl

/-- Definition 11.2. -/
def Preserves (ρ : Projection W V) (τ' : CNF W) (τ : CNF V) : Prop :=
  ∀ π, LocallyConsistent τ π → LocallyConsistent τ' (ρ.pull π)

def rename (f : W → V) : Projection W V := fun w => .lit (f w, true)

@[simp] theorem mem_pull_rename {f : W → V} {π l} : l ∈ (rename f).pull π ↔ (f l.1, l.2) ∈ π := by
  simp [mem_pull, rename, Image.Is]

/-- First `σ`, then `ρ`. -/
def andThen (σ : Projection U W) (ρ : Projection W V) : Projection U V := fun u =>
  match σ u with
  | .const c => .const c
  | .lit (w, s) => match ρ w with
    | .const c => .const (s == c)
    | .lit (v, s') => .lit (v, s == s')

@[simp] theorem pull_andThen (σ : Projection U W) (ρ : Projection W V) (π) : (σ.andThen ρ).pull π = σ.pull (ρ.pull π) := by
  ext ⟨u, b⟩
  simp only [mem_pull, andThen]
  rcases σ u with c | ⟨w, s⟩
  · rfl
  · simp only [Image.Is, mem_pull]
    rcases ρ w with c | ⟨v, c⟩ <;> cases s <;> cases b <;> cases c <;> simp

/-- The tree `T^ρ`. -/
def tree (ρ : Projection W V) : DecisionTree W β → DecisionTree V β
  | .leaf b => .leaf b
  | .query w next => match ρ w with
    | .const c => tree ρ (next c)
    | .lit l => .query l.1 fun c => tree ρ (next (l.2 == c))

theorem depth_tree (ρ : Projection W V) (T : DecisionTree W β) : (ρ.tree T).depth ≤ T.depth := by
  induction T with
  | leaf b => exact le_rfl
  | query w next ih =>
    have := ih false
    have := ih true
    rw [tree]
    rcases ρ w with (_ | _) | ⟨v, _ | _⟩ <;> simp [DecisionTree.depth] <;> omega

/-- Equation (11.2). -/
theorem reaches_tree (ρ : Projection W V) (T : DecisionTree W β) (π b) : Reaches (ρ.tree T) π b ↔ Reaches T (ρ.pull π) b := by
  induction T with
  | leaf b => rfl
  | query w next ih =>
    simp only [tree, Reaches, mem_pull]
    rcases ρ w with (_ | _) | ⟨v, _ | _⟩ <;> simp [Reaches, Image.Is, ih, or_comm]

end Projection

/-- Any `S` DNFs of width `k` over `τ'` collapse, under one projection to `τ`, to decision trees of height `D`. -/
def Switches (τ' : CNF W) (τ : CNF V) (S k D : ℕ) : Prop :=
  ∀ (ι : Type) (s : Finset ι) (P : ι → Set (Literal W) → Prop), s.card ≤ S → (∀ j ∈ s, Narrow k (P j)) →
    ∃ ρ : Projection W V, ρ.Preserves τ' τ ∧ ∀ j ∈ s, ∃ T, T.depth ≤ D ∧ LocallyDecides τ T fun π => P j (ρ.pull π)

theorem Switches.mono {τ' : CNF W} {τ : CNF V} {S k D D'} (h : Switches τ' τ S k D) (hD : D ≤ D') : Switches τ' τ S k D' := by
  intro ι s P few narrow
  obtain ⟨ρ, hρ, trees⟩ := h ι s P few narrow
  exact ⟨ρ, hρ, fun j hj => (trees j hj).imp fun _ hT => ⟨hT.1.trans hD, hT.2⟩⟩

end DepthHierarchy
end

-- Shared.ProofSystems.Consistency
section
/-!
# Local consistency

An examiner asks for the values of variables and remembers at most `t` answers. A CNF is `t`-consistent if she can be
answered so that what she remembers never falsifies a clause (Atserias and Dalmau).
-/
namespace ProofSystems
variable {V : Type}

/-- A partial assignment, as the list of the literals that it makes true. -/
abbrev PartialAssignment (V : Type) := List (Literal V)

def PartialAssignment.Falsifies (π : PartialAssignment V) (C : Clause V) : Prop := ∀ l ∈ C, (l.1, !l.2) ∈ π

/-- The family `H` of partial assignments is a winning strategy in the existential `t`-pebble game on `Φ`. -/
structure CNF.Strategy (Φ : CNF V) (t : Nat) (H : PartialAssignment V → Prop) : Prop where
  empty : H []
  one_value : ∀ π, H π → ∀ v, ¬((v, true) ∈ π ∧ (v, false) ∈ π)
  forget : ∀ π π', H π → π' ⊆ π → H π'
  extend : ∀ π, H π → π.length < t → ∀ v, ∃ b, H ((v, b) :: π)
  safe : ∀ π, H π → ∀ C ∈ Φ, ¬π.Falsifies C

def CNF.Consistent (Φ : CNF V) (t : Nat) : Prop := ∃ H, Φ.Strategy t H

end ProofSystems
end

-- DepthHierarchy.Adversary
section
/-!
# Questioning an adversary (Section 10)

A `Strategy` for `τ` (Definition 10.1) answers questions about the variables, and never shows a false clause to a questioner who
remembers at most `t` answers. So it can be asked the questions of a shallow decision tree.
-/
namespace DepthHierarchy
open ProofSystems Complexity
variable {V β : Type} {τ : CNF V} {t : ℕ} {H : PartialAssignment V → Prop} {π π' : PartialAssignment V}

/-- A list of answers, as a set. -/
def answers (π : PartialAssignment V) : Set (Literal V) := {l | l ∈ π}

@[simp] theorem mem_answers {l : Literal V} : l ∈ answers π ↔ l ∈ π := Iff.rfl

theorem answers_mono (h : π ⊆ π') : answers π ⊆ answers π' := fun _ hl => h hl

theorem consistent_answers (S : τ.Strategy t H) (h : H π) : LocallyConsistent τ (answers π) where
  one_value := by
    rintro ⟨v, b⟩ h₁ h₂
    cases b
    · exact S.one_value π h v ⟨h₂, h₁⟩
    · exact S.one_value π h v ⟨h₁, h₂⟩
  safe C hC := by
    by_contra! falsified
    exact S.safe π h C hC falsified

/-- Ask the questions of the tree `T`. -/
theorem ask (S : τ.Strategy t H) (T : DecisionTree V β) (h : H π) (room : π.length + T.depth ≤ t) :
    ∃ π' b, H π' ∧ π ⊆ π' ∧ π'.length ≤ π.length + T.depth ∧ Reaches T (answers π') b := by
  induction T generalizing π with
  | leaf b => exact ⟨π, b, h, List.Subset.refl _, le_rfl, rfl⟩
  | query y next ih =>
    have lower := DecisionTree.depth_next_lt y next
    obtain ⟨c, hc⟩ := S.extend π h (by have := lower true; omega) y
    have := lower c
    obtain ⟨π', b, h', sub, short, reaches⟩ := ih c hc (by rw [List.length_cons]; omega)
    rw [List.length_cons] at short
    exact ⟨π', b, h', fun l hl => sub (.tail _ hl), by omega, c, sub (.head _), reaches⟩

/-- Forget every answer that the tree `T` did not need. -/
theorem forget (S : τ.Strategy t H) {T : DecisionTree V β} {b : β} (h : H π) (reaches : Reaches T (answers π) b) :
    ∃ π', H π' ∧ π'.length ≤ T.depth ∧ Reaches T (answers π') b := by
  obtain ⟨branch, short, sub, enough⟩ := narrow_reaches T b _ reaches
  exact ⟨branch, S.forget π branch h sub, short, enough _ fun _ hl => hl⟩

end DepthHierarchy
end

-- DepthHierarchy.Formulas.Ordering
section
/-!
# The ordering principle (Section 11.3)
-/
namespace DepthHierarchy
open ProofSystems

namespace OP
variable (m : ℕ)

inductive Var
  | precedes (a b : Fin m)
  | aux (b : Fin m) (j : Fin (m + 1))

inductive Clause
  | irreflexive (a : Fin m)
  | transitive (a b c : Fin m)
  | notMinimal (b : Fin m) (piece : Piece m)

def lit : Clause m → Fin 3 → Literal (Var m)
  | .irreflexive a => fun _ => (.precedes a a, false)
  | .transitive a b c => ![(.precedes a b, false), (.precedes b c, false), (.precedes a c, true)]
  | .notMinimal b piece => split (.aux b) (fun a => (.precedes a b, true)) piece

instance : Finite (Var m) := .of_equiv _ (proxy_equiv% _)
instance : Finite (Clause m) := .of_equiv _ (proxy_equiv% _)

end OP

/-- "In a strict partial order on `m` points, every point has another below it." -/
abbrev OP (m : ℕ) : ThreeCNF := { Var := OP.Var m, Clause := OP.Clause m, lit := OP.lit m }

end DepthHierarchy
end

-- DepthHierarchy.Formulas.Lift
section
/-!
# Hiding the variables of a 3-CNF in tables (Definition 12.1)

Every table has `K` rows and `q` colors. In the root table only row 0 is uncolored. Chains of `q` matchings, which preserve
colors, lead from there to a table for each variable of `τ`, and from those to a table for each clause. So every table has one
uncolored row. The values in the uncolored rows must satisfy `τ`, but no variable says where those rows are.
-/
namespace DepthHierarchy
open ProofSystems

namespace Lift
variable (τ : ThreeCNF) (q K : ℕ)

/-- A chain leads from the root table to the table of `y`, or to the table of `c` from that of its `j`th variable. -/
inductive Chain
  | toVar (y : τ.Var)
  | toClause (c : τ.Clause) (j : Fin 3)

inductive Table
  | root
  | ofVar (y : τ.Var)
  | ofClause (c : τ.Clause)
  /-- The `i`th table of a chain, for `0 < i < q`. -/
  | inner (ch : Chain τ) (i : Fin (q + 1))

inductive Var
  /-- Row `r` of the table `X` has the color `w`. -/
  | color (X : Table τ q) (r : Fin K) (w : Fin q)
  /-- The value in row `r` of the table of `y`. -/
  | value (y : τ.Var) (r : Fin K)
  /-- The value in row `r` of table `i + 1` of the chain of `(c, j)`. The last of these is column `j` of the table of `c`. -/
  | carried (c : τ.Clause) (j : Fin 3) (i : Fin q) (r : Fin K)
  /-- Row `r` of table `i` of the chain is matched with row `s` of table `i + 1`. -/
  | matched (ch : Chain τ) (i : Fin q) (r s : Fin K)
  /-- The variables that split the clause "row `r` has a partner". -/
  | aux (ch : Chain τ) (i : Fin q) (forward : Bool) (r : Fin K) (s : Fin (K + 1))

inductive Clause
  | root (r : Fin K) (w : Fin q)
  | somePartner (ch : Chain τ) (i : Fin q) (forward : Bool) (r : Fin K) (piece : Piece K)
  | onePartner (ch : Chain τ) (i : Fin q) (forward : Bool) (r s s' : Fin K) (h : s ≠ s')
  | sameColor (ch : Chain τ) (i : Fin q) (r s : Fin K) (w : Fin q) (b : Bool)
  | sameValue (c : τ.Clause) (j : Fin 3) (i : Fin q) (r s : Fin K) (b : Bool)
  | row (c : τ.Clause) (r : Fin K)

variable {τ q K}

def Chain.source : Chain τ → Table τ q
  | .toVar _ => .root
  | .toClause c j => .ofVar (τ.lit c j).1

def Chain.target : Chain τ → Table τ q
  | .toVar y => .ofVar y
  | .toClause c _ => .ofClause c

/-- The `q + 1` tables of a chain. -/
def Chain.table (ch : Chain τ) (i : Fin (q + 1)) : Table τ q :=
  if i.val = 0 then ch.source else if i.val = q then ch.target else .inner ch i

/-- The literal "in table `i` of the chain of `(c, j)`, row `r` holds `b`". The first table is that of a variable, and its values
are negated if the variable is negated in `c`. -/
def holds (c : τ.Clause) (j : Fin 3) (i : Fin (q + 1)) (r : Fin K) (b : Bool) : Literal (Var τ q K) :=
  Fin.cases (.value (τ.lit c j).1 r, (τ.lit c j).2 == b) (fun i => (.carried c j i r, b)) i

/-- Row `r` has the partner `s` in the `i`th matching, read forwards or backwards. -/
def partner (ch : Chain τ) (i : Fin q) (forward : Bool) (r s : Fin K) : Var τ q K :=
  if forward then .matched ch i r s else .matched ch i s r

def lit : Clause τ q K → Fin 3 → Literal (Var τ q K)
  | .root r w => fun _ => (.color .root r w, decide (r.val ≠ 0 ∧ r.val % q = w.val))
  | .somePartner ch i forward r piece => split (.aux ch i forward r) (fun s => (partner ch i forward r s, true)) piece
  | .onePartner ch i forward r s s' _ =>
    ![(partner ch i forward r s, false), (partner ch i forward r s', false), (partner ch i forward r s', false)]
  | .sameColor ch i r s w b =>
    ![(.matched ch i r s, false), (.color (ch.table i.castSucc) r w, !b), (.color (ch.table i.succ) s w, b)]
  | .sameValue c j i r s b => ![(.matched (.toClause c j) i r s, false), holds c j i.castSucc r (!b), holds c j i.succ s b]
  | .row c r => fun j => holds c j (Fin.last q) r true

section
set_option synthInstance.maxSize 2048 in
instance : Finite (Chain τ) := .of_equiv _ (proxy_equiv% _)
set_option synthInstance.maxSize 2048 in
instance : Finite (Table τ q) := .of_equiv _ (proxy_equiv% _)
set_option synthInstance.maxSize 2048 in
instance : Finite (Var τ q K) := .of_equiv _ (proxy_equiv% _)
set_option synthInstance.maxSize 2048 in
instance : Finite (Clause τ q K) := .of_equiv _ (proxy_equiv% _)
end

/-- The number of rows: `10 M` decoys of each color, and the uncolored row. -/
abbrev rows (q M : ℕ) : ℕ := 10 * M * q + 1

end Lift

/-- `Lift_{q,M}(τ)`. -/
abbrev lift (q M : ℕ) (τ : ThreeCNF) : ThreeCNF :=
  { Var := Lift.Var τ q (Lift.rows q M), Clause := Lift.Clause τ q (Lift.rows q M), lit := Lift.lit }

/-- The result of lifting `d` times. -/
def liftTimes (q M : ℕ) (τ : ThreeCNF) : ℕ → ThreeCNF
  | 0 => τ
  | d + 1 => lift q M (liftTimes q M τ d)

/-- The formula `τ_{d,k,n}` of Definition 12.5. The last lift has `k` shares. Undoing it leaves trees of height `D`, and the
`d` lifts before it have enough shares to withstand that width. -/
def separating (d k n : ℕ) : ThreeCNF :=
  let h := 8 * n
  let D := k * h
  lift k (2 ^ 14 * k) (liftTimes (D * h) (2 ^ 14 * D) (OP (D * h)) d)

/-- The formula `η_d(a)` of Section 17.1. -/
def eta (d a : ℕ) : ThreeCNF := liftTimes a a (OP a) d

end DepthHierarchy
end

-- DepthHierarchy.Evaluation
section
/-!
# One level for each lift (Section 15.1)

All the lower bounds use this file. Each of them regards the formulas of a proof as the gates of a circuit. Undoing one lift
replaces one more level of these gates by shallow decision trees.
-/
namespace DepthHierarchy
open ProofSystems Complexity
variable {U V W G : Type}

/-- The gates of level 0 are decision trees. Every other gate is a DNF in gates of lower levels: `Fires g L` says that the
values of gates listed in `L` make `g` true. -/
structure Layers (U G : Type) where
  level : G → ℕ
  input : G → DecisionTree U Bool
  Fires : G → Set (Literal G) → Prop
  layered : ∀ g L L', 0 < level g → (∀ l : Literal G, level l.1 < level g → l ∈ L → l ∈ L') → Fires g L → Fires g L'
  /-- The gates that have to be evaluated. -/
  gates : Finset G

/-- A `D`-evaluation of the first `j` levels over `τ` (Definition 15.1), together with the projection that led to `τ` from the
original CNF `Φ`. -/
structure Evaluation (C : Layers U G) (Φ : CNF U) (τ : CNF V) (j D : ℕ) where
  σ : Projection U V
  preserves : σ.Preserves Φ τ
  tree : G → DecisionTree V Bool
  shallow : ∀ g, (tree g).depth ≤ D
  inputs : ∀ g, C.level g = 0 → ∀ π b, Reaches (tree g) π b ↔ Reaches (C.input g) (σ.pull π) b
  decides : ∀ g ∈ C.gates, 0 < C.level g → C.level g ≤ j → LocallyDecides τ (tree g) fun π => C.Fires g (known tree π)

namespace Evaluation
variable {C : Layers U G} {Φ : CNF U} {j k w D S : ℕ}

/-- Level 0 is already made of trees. -/
def initial {τ : CNF V} (σ : Projection U V) (hσ : σ.Preserves Φ τ) (hk : ∀ g, (C.input g).depth ≤ k) :
    Evaluation C Φ τ 0 k where
  σ := σ
  preserves := hσ
  tree g := σ.tree (C.input g)
  shallow g := (σ.depth_tree _).trans (hk g)
  inputs _ _ := σ.reaches_tree _
  decides _ _ h h' := by omega

/-- **Lemma 15.2.** The gates of the next level are narrow DNFs, so one projection turns them all into trees. -/
theorem extend {τ' : CNF W} {τ : CNF V} (E : Evaluation C Φ τ' j k) (few : C.gates.card ≤ S)
    (narrow : ∀ g ∈ C.gates, Narrow w (C.Fires g)) (switch : Switches τ' τ S (w * k) D) (hk : k ≤ D) :
    Nonempty (Evaluation C Φ τ (j + 1) D) := by
  classical
  obtain ⟨ρ, hρ, collapse⟩ := switch G C.gates (fun g π => C.Fires g (known E.tree π)) few
    fun g hg => (narrow g hg).comp_known E.shallow
  choose new new_shallow new_decides using collapse
  let T g := if h : g ∈ C.gates ∧ C.level g = j + 1 then new g h.1 else ρ.tree (E.tree g)
  have old : ∀ g, C.level g ≤ j → ∀ π b, Reaches (T g) π b ↔ Reaches (E.tree g) (ρ.pull π) b := fun g hg π b => by
    rw [show T g = _ from dif_neg (by omega), ρ.reaches_tree]
  refine ⟨E.σ.andThen ρ, fun π hπ => ?_, T, fun g => ?_, fun g hg π b => ?_, fun g hg pos low π hπ b hb => ?_⟩
  · simpa using E.preserves _ (hρ π hπ)
  · simp only [T]
    split
    · exact new_shallow _ _
    · exact (ρ.depth_tree _).trans ((E.shallow g).trans hk)
  · rw [old g (by omega), E.inputs g hg, Projection.pull_andThen]
  · have same : C.Fires g (known E.tree (ρ.pull π)) ↔ C.Fires g (known T π) :=
      ⟨C.layered g _ _ pos fun l hl => (old l.1 (by omega) π l.2).2,
        C.layered g _ _ pos fun l hl => (old l.1 (by omega) π l.2).1⟩
    refine Iff.trans ?_ same
    by_cases top : C.level g = j + 1
    · rw [show T g = _ from dif_pos ⟨hg, top⟩] at hb
      exact new_decides g hg π hπ b hb
    · exact E.decides g hg pos (by omega) _ (hρ π hπ) b ((old g (by omega) π b).1 hb)

/-- Undoing `d` lifts evaluates `d` more levels, and the trees keep their height. -/
theorem descend {q M : ℕ} {τ : ThreeCNF} (few : C.gates.card ≤ S) (narrow : ∀ g ∈ C.gates, Narrow w (C.Fires g))
    (switch : ∀ τ : ThreeCNF, Switches (lift q M τ).toCNF τ.toCNF S (w * D) D) (d : ℕ)
    (E : Evaluation C Φ (liftTimes q M τ d).toCNF j D) : Nonempty (Evaluation C Φ τ.toCNF (j + d) D) := by
  induction d generalizing j with
  | zero => exact ⟨E⟩
  | succ d ih =>
    obtain ⟨E'⟩ := E.extend few narrow (switch (liftTimes q M τ d)) le_rfl
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact ih E'

end Evaluation
end DepthHierarchy
end

-- DepthHierarchy.LowerBound.Defender
section
/-!
# An adversary who answers questions about formulas

Once formulas have become shallow decision trees, the adversary for the ordering principle can be asked about whole formulas.
This is all that the lower bounds need to know about evaluations. The set of formulas need not be closed under subformulas,
because a disjunction that no rule takes apart can have any tree at all.
-/
namespace DepthHierarchy
open ProofSystems Complexity LK
variable {U V : Type}

/-- An adversary who defends `Φ` against a questioner who remembers the values of `r` formulas. At each moment it `Shows` a set
of formulas that it claims are true. The claims falsify no clause, and they respect negation and the disjunctions in `𝒟`. -/
structure Defender (Φ : CNF U) (𝒟 : Formula U → Prop) (r : ℕ) where
  Shows : Set (Formula U) → Prop
  start : ∃ K, Shows K
  /-- The questioner holds the adversary to some of its claims, and asks about further formulas. -/
  move {K} : Shows K → ∀ kept asked : List (Formula U), (∀ φ ∈ kept, φ ∈ K) → kept.length + asked.length ≤ r →
    ∃ K', Shows K' ∧ (∀ φ ∈ kept, φ ∈ K') ∧ ∀ φ ∈ asked, φ ∈ K' ∨ φ.neg ∈ K'
  one_value {K φ} : Shows K → φ ∈ K → φ.neg ∉ K
  or_true {K Θ} : Shows K → 𝒟 (.or Θ) → .or Θ ∈ K → ∃ θ ∈ Θ, θ ∈ K
  or_false {K Θ} : Shows K → 𝒟 (.or Θ) → (Formula.or Θ).neg ∈ K → ∀ θ ∈ Θ, θ ∉ K
  safe {K C} : Shows K → C ∈ Φ → ∃ l ∈ C, (Formula.lit l).neg ∉ K

/-- Any `S` formulas with `d` levels above a bottom level of fan-in `k` are respected by some defender of `Φ`, which respects
all the bottom gates as well. -/
def Defensible (Φ : CNF U) (d k S r : ℕ) : Prop :=
  ∀ 𝒟 : List (Formula U), 𝒟.length ≤ S → (∀ φ ∈ 𝒟, DepthFanIn d k φ) →
    Nonempty (Defender Φ (fun φ => φ ∈ 𝒟 ∨ DepthFanIn 0 k φ) r)

namespace Defender

/-! ## Formulas as gates -/

/-- A gate is a variable or a disjunction. -/
abbrev Gate (U : Type) := U ⊕ List (Formula U)

/-- Every formula is a gate or the negation of one. -/
def signed : Formula U → Literal (Gate U)
  | .lit l => (.inl l.1, l.2)
  | .or Θ => (.inr Θ, true)
  | .and Θ => (.inr (Θ.map Formula.neg), false)

theorem signed_neg (φ : Formula U) : signed φ.neg = negate (signed φ) := by
  cases φ <;> simp [signed, Function.comp_def]

/-- The tree that looks for a true literal in a list of literals. -/
def anyOf : List (Formula U) → DecisionTree U Bool
  | .lit l :: Θ => .query l.1 fun c => if c = l.2 then .leaf true else anyOf Θ
  | _ => .leaf false

theorem depth_anyOf (Θ : List (Formula U)) : (anyOf Θ).depth ≤ Θ.length := by
  induction Θ with
  | nil => exact le_rfl
  | cons θ Θ ih => rcases θ with ⟨v, _ | _⟩ | _ | _ <;> simp [anyOf, DecisionTree.depth, ih]

theorem anyOf_decides (Φ : CNF U) (ls : List (Literal U)) : LocallyDecides Φ (anyOf (ls.map .lit)) fun π => ∃ l ∈ ls, l ∈ π := by
  intro π hπ b
  induction ls with
  | nil => rintro rfl; simp
  | cons l ls ih =>
    rintro ⟨c, hc, h⟩
    simp only [List.mem_cons, exists_eq_or_imp]
    by_cases same : c = l.2
    · subst same
      simp only [ite_true] at h
      exact iff_of_true h.symm (.inl hc)
    · simp only [if_neg same] at h
      exact (ih h).trans (or_iff_right fun hl => same (hπ.unique hc hl)).symm

/-- The number of levels above the bottom gates of fan-in `k`. -/
noncomputable def level (k : ℕ) : Gate U → ℕ
  | .inl _ => 0
  | .inr Θ => sInf {d | DepthFanIn d k (.or Θ)}

theorem level_le {d k} {φ : Formula U} (h : DepthFanIn d k φ) : level k (signed φ).1 ≤ d := by
  cases φ with
  | lit l => exact Nat.zero_le d
  | or Θ => exact Nat.sInf_le h
  | and Θ => exact Nat.sInf_le (by simpa using h.neg)

theorem depthFanIn_level {d k} {Θ : List (Formula U)} (h : DepthFanIn d k (.or Θ)) : DepthFanIn (level k (.inr Θ)) k (.or Θ) :=
  Nat.sInf_mem (s := {d | DepthFanIn d k (.or Θ)}) ⟨d, h⟩

theorem _root_.DepthHierarchy.LK.DepthFanIn.disjunct {d k} {Θ : List (Formula U)} {θ} (h : DepthFanIn (d + 1) k (.or Θ))
    (hθ : θ ∈ Θ) : DepthFanIn d k θ := by
  cases h with
  | bottomOr _ => obtain ⟨l, _, rfl⟩ := List.mem_map.1 hθ; exact .lit l
  | or h => exact h θ hθ

theorem level_lt {k} {Θ : List (Formula U)} {θ} (pos : 0 < level k (.inr Θ)) (hθ : θ ∈ Θ) :
    level k (signed θ).1 < level k (.inr Θ) := by
  obtain ⟨d, hd⟩ := Nat.nonempty_of_pos_sInf pos
  have h := depthFanIn_level hd
  rw [← Nat.sub_add_cancel pos] at h
  have := level_le (h.disjunct hθ)
  omega

open Classical in
/-- The bottom gates are trees of height `k`. A disjunction above them is true as soon as one of its members is. -/
noncomputable def layers (k : ℕ) (𝒟 : List (Formula U)) : Layers U (Gate U) where
  level := level k
  input := Sum.elim (fun v => .query v .leaf) fun Θ => anyOf (Θ.take k)
  Fires g L := ∃ Θ, g = .inr Θ ∧ ∃ θ ∈ Θ, signed θ ∈ L
  layered := by
    rintro _ L L' pos lower ⟨Θ, rfl, θ, hθ, h⟩
    exact ⟨Θ, rfl, θ, hθ, lower _ (level_lt pos hθ) h⟩
  gates := (𝒟.map fun φ => (signed φ).1).toFinset

variable {k : ℕ} {𝒟 : List (Formula U)}

theorem layers_few : (layers k 𝒟).gates.card ≤ 𝒟.length := by
  classical
  exact (List.toFinset_card_le _).trans (List.length_map _).le

theorem layers_narrow (g : Gate U) : Narrow 1 ((layers k 𝒟).Fires g) := by
  rintro L ⟨Θ, rfl, θ, hθ, h⟩
  exact ⟨[signed θ], le_rfl, List.forall_mem_singleton.2 h, fun L' h' => ⟨Θ, rfl, θ, hθ, h' _ (.head _)⟩⟩

theorem layers_shallow (hk : 1 ≤ k) : ∀ g, ((layers k 𝒟).input g).depth ≤ k
  | .inl _ => hk
  | .inr _ => (depth_anyOf _).trans (List.length_take_le _ _)

/-! ## From an evaluation to a defender -/

variable {Φ : CNF U} {τ : CNF V} {d D : ℕ} (E : Evaluation (layers k 𝒟) Φ τ d D)

/-- The formulas that `π` forces. -/
def forced (π : Set (Literal V)) : Set (Formula U) := {φ | signed φ ∈ known E.tree π}

theorem neg_mem_forced {π} {φ : Formula U} : φ.neg ∈ forced E π ↔ Reaches (E.tree (signed φ).1) π (!(signed φ).2) := by
  rw [forced, Set.mem_ofPred, signed_neg]
  rfl

theorem lit_mem_forced {π l} : .lit l ∈ forced E π ↔ l ∈ E.σ.pull π :=
  (E.inputs (.inl l.1) rfl π l.2).trans ⟨fun ⟨_, h, e⟩ => by cases (e : _ = _); exact h, fun h => ⟨l.2, h, rfl⟩⟩

/-- Conditions (b) and (c) of Definition 15.1. -/
theorem or_decides (deep : ∀ φ ∈ 𝒟, DepthFanIn d k φ) {Θ} (h : .or Θ ∈ 𝒟 ∨ DepthFanIn 0 k (.or Θ)) :
    LocallyDecides τ (E.tree (.inr Θ)) fun π => ∃ θ ∈ Θ, θ ∈ forced E π := by
  classical
  intro π hπ b hb
  by_cases bottom : DepthFanIn 0 k (.or Θ)
  · rw [E.inputs (.inr Θ) (Nat.le_zero.1 (level_le bottom))] at hb
    obtain ⟨ls, short, rfl⟩ : ∃ ls : List (Literal U), ls.length ≤ k ∧ Θ = ls.map .lit := by
      cases bottom with | bottomOr short => exact ⟨_, short, rfl⟩
    simp only [layers, Sum.elim_inr] at hb
    rw [List.take_of_length_le (by simpa using short)] at hb
    refine (anyOf_decides Φ ls _ (E.preserves π hπ) b hb).trans ?_
    simp only [List.mem_map, exists_exists_and_eq_and, lit_mem_forced]
  · have mem := h.resolve_right bottom
    have pos : 0 < level k (.inr Θ) := Nat.pos_of_ne_zero fun e => bottom (e ▸ depthFanIn_level (deep _ mem))
    have gate : .inr Θ ∈ (layers k 𝒟).gates := List.mem_toFinset.2 (List.mem_map.2 ⟨_, mem, rfl⟩)
    exact (E.decides _ gate pos (level_le (deep _ mem)) π hπ b hb).trans
      ⟨fun ⟨_, e, h⟩ => by cases e; exact h, fun h => ⟨Θ, rfl, h⟩⟩

variable {t : ℕ} {H : PartialAssignment V → Prop}

theorem keep_only (S : τ.Strategy t H) {π} (h : H π) {kept : List (Formula U)} (sub : ∀ φ ∈ kept, φ ∈ forced E (answers π)) :
    ∃ π', H π' ∧ π'.length ≤ kept.length * D ∧ ∀ φ ∈ kept, φ ∈ forced E (answers π') := by
  have narrow : Narrow kept.length fun L => ∀ φ ∈ kept, signed φ ∈ L := fun L hL =>
    ⟨kept.map signed, (List.length_map _).le, List.forall_mem_map.2 hL, fun _ => List.forall_mem_map.1⟩
  obtain ⟨π', short, sub, enough⟩ := narrow.comp_known E.shallow _ sub
  exact ⟨π', S.forget π π' h sub, short, enough _ fun _ hl => hl⟩

theorem ask_all (S : τ.Strategy t H) {π} (h : H π) (asked : List (Formula U)) (room : π.length + asked.length * D ≤ t) :
    ∃ π', H π' ∧ π ⊆ π' ∧ ∀ φ ∈ asked, φ ∈ forced E (answers π') ∨ φ.neg ∈ forced E (answers π') := by
  induction asked generalizing π with
  | nil => exact ⟨π, h, List.Subset.refl _, by simp⟩
  | cons φ rest ih =>
    rw [List.length_cons, Nat.succ_mul] at room
    have := E.shallow (signed φ).1
    obtain ⟨π₁, b, h₁, sub₁, short, reaches⟩ := ask S (E.tree (signed φ).1) h (by omega)
    obtain ⟨π₂, h₂, sub₂, decided⟩ := ih h₁ (by omega)
    refine ⟨π₂, h₂, List.Subset.trans sub₁ sub₂, List.forall_mem_cons.2 ⟨?_, decided⟩⟩
    have reaches := reaches.mono (answers_mono sub₂)
    rcases Bool.eq_or_eq_not b (signed φ).2 with rfl | rfl
    · exact .inl reaches
    · exact .inr ((neg_mem_forced E).2 reaches)

/-- An evaluation by trees of height `D`, and an adversary against `r D` remembered answers, make a defender. -/
def ofEvaluation {r : ℕ} (S : τ.Strategy t H) (room : r * D ≤ t) (deep : ∀ φ ∈ 𝒟, DepthFanIn d k φ) :
    Defender Φ (fun φ => φ ∈ 𝒟 ∨ DepthFanIn 0 k φ) r where
  Shows K := ∃ π, H π ∧ K = forced E (answers π)
  start := ⟨_, [], S.empty, rfl⟩
  move := by
    rintro _ ⟨π, h, rfl⟩ kept asked sub few
    obtain ⟨π₁, h₁, short, still⟩ := keep_only E S h sub
    have := Nat.mul_le_mul_right D few
    rw [Nat.add_mul] at this
    obtain ⟨π₂, h₂, sub, decided⟩ := ask_all E S h₁ asked (by omega)
    exact ⟨_, ⟨π₂, h₂, rfl⟩, fun φ hφ => Reaches.mono (still φ hφ) (answers_mono sub), decided⟩
  one_value := by
    rintro _ φ ⟨π, h, rfl⟩ yes no
    rw [neg_mem_forced] at no
    simpa using Reaches.unique (consistent_answers S h) yes no
  or_true := by
    rintro _ Θ ⟨π, h, rfl⟩ hΘ yes
    exact (or_decides E deep hΘ _ (consistent_answers S h) true yes).1 rfl
  or_false := by
    rintro _ Θ ⟨π, h, rfl⟩ hΘ no θ hθ yes
    rw [neg_mem_forced] at no
    exact Bool.false_ne_true ((or_decides E deep hΘ _ (consistent_answers S h) false no).2 ⟨θ, hθ, yes⟩)
  safe := by
    rintro _ C ⟨π, h, rfl⟩ hC
    obtain ⟨l, hl, safe⟩ := (E.preserves _ (consistent_answers S h)).safe C hC
    exact ⟨l, hl, by rwa [Formula.neg, lit_mem_forced]⟩

end Defender
end DepthHierarchy
end

-- Shared.ProofSystems.Derivation.Basic
section
/-!
# Working with derivations

Facts that hold in every proof system: induction over the lines, concatenation, and simulation of one system by another.
-/
namespace ProofSystems
variable {Line Line' : Type} {R R' : List Line → Line → Prop} {S : List Line' → Line' → Prop} {lines lines' : List Line}

namespace Derivation

/-- A property that every inference preserves holds for all lines. -/
theorem forall_mem (h : Derivation R lines) {P : Line → Prop}
    (step : ∀ ps l, R ps l → (∀ p ∈ ps, P p) → P l) : ∀ l ∈ lines, P l := by
  induction h with
  | nil => simp
  | cons _ hr hs ih => exact List.forall_mem_cons.2 ⟨step _ _ hr fun p hp => ih p (hs hp), ih⟩

/-- It is enough that the inferences among the lines preserve the property. -/
theorem forall_mem_within (h : Derivation R lines) {P : Line → Prop}
    (step : ∀ ps l, R ps l → l ∈ lines → ps ⊆ lines → (∀ p ∈ ps, P p) → P l) : ∀ l ∈ lines, P l := by
  induction h with
  | nil => simp
  | cons _ hr hs ih =>
    have ih := ih fun ps l hr hl hs => step ps l hr (.tail _ hl) (List.subset_cons_of_subset _ hs)
    exact List.forall_mem_cons.2 ⟨step _ _ hr (.head _) (List.subset_cons_of_subset _ hs) fun p hp => ih p (hs hp), ih⟩

theorem exists_premises (h : Derivation R lines) : ∀ l ∈ lines, ∃ ps, R ps l ∧ ps ⊆ lines :=
  h.forall_mem_within fun ps _ hr _ hs _ => ⟨ps, hr, hs⟩

/-- A translation of lines that respects inferences translates derivations. -/
theorem map (h : Derivation R lines) (f : Line → Line') (hf : ∀ ps l, R ps l → ∃ qs, S qs (f l) ∧ qs ⊆ ps.map f) :
    Derivation S (lines.map f) := by
  induction h with
  | nil => exact nil
  | cons _ hr hs ih =>
    obtain ⟨qs, hq, hsub⟩ := hf _ _ hr
    exact ih.cons hq (List.Subset.trans hsub (List.map_subset f hs))

theorem mono (h : Derivation R lines) (hR : ∀ ps l, R ps l → R' ps l) : Derivation R' lines := by
  simpa using h.map id fun ps l hr => ⟨ps, hR ps l hr, by simp⟩

theorem append (h : Derivation R lines) (h' : Derivation R lines') : Derivation R (lines ++ lines') := by
  induction h with
  | nil => exact h'
  | cons _ hr hs ih => exact ih.cons hr (List.subset_append_of_subset_left _ hs)

/-- If each inference can be imitated in at most `c` lines, then a derivation can be imitated in `c` times as many. -/
theorem simulate (h : Derivation R lines) (f : Line → Line') (c : Nat)
    (step : ∀ ps l, R ps l → ∀ old, Derivation S old → (∀ p ∈ ps, f p ∈ old) →
      ∃ new, Derivation S new ∧ old ⊆ new ∧ f l ∈ new ∧ new.length ≤ old.length + c) :
    ∃ new, Derivation S new ∧ (∀ l ∈ lines, f l ∈ new) ∧ new.length ≤ c * lines.length := by
  induction h with
  | nil => exact ⟨[], nil, by simp, by simp⟩
  | cons _ hr hs ih =>
    obtain ⟨old, hold, hmem, hlen⟩ := ih
    obtain ⟨new, hnew, hsub, hl, hlen'⟩ := step _ _ hr old hold fun p hp => hmem p (hs hp)
    refine ⟨new, hnew, List.forall_mem_cons.2 ⟨hl, fun l h => hsub (hmem l h)⟩, ?_⟩
    rw [List.length_cons, Nat.mul_succ]; omega

/-- The lines numbered from the oldest: each is inferred from lines with smaller numbers. -/
theorem exists_numbering [Inhabited Line] (h : Derivation R lines) :
    ∃ line : Nat → Line, (∀ l, l ∈ lines ↔ ∃ i < lines.length, line i = l) ∧
      ∀ i < lines.length, ∃ ps, R ps (line i) ∧ ∀ p ∈ ps, ∃ j < i, line j = p := by
  induction h with
  | nil => exact ⟨default, by simp, by simp⟩
  | @cons old ps l _ hr hs ih =>
    obtain ⟨line, hmem, hstep⟩ := ih
    refine ⟨fun i => if i < old.length then line i else l, fun a => ?_, fun i hi => ?_⟩
    · rw [List.mem_cons, hmem]
      constructor
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨old.length, by simp, by simp⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, if_pos hi⟩
      · rintro ⟨i, -, rfl⟩
        by_cases hi : i < old.length
        · exact .inr ⟨i, hi, (if_pos hi).symm⟩
        · exact .inl (if_neg hi)
    · by_cases hi' : i < old.length
      · obtain ⟨qs, hq, hqs⟩ := hstep i hi'
        refine ⟨qs, by simpa [hi'] using hq, fun p hp => ?_⟩
        obtain ⟨j, hj, rfl⟩ := hqs p hp
        exact ⟨j, hj, if_pos (by omega)⟩
      · refine ⟨ps, by simpa [hi'] using hr, fun p hp => ?_⟩
        obtain ⟨j, hj, rfl⟩ := (hmem p).1 (hs hp)
        exact ⟨j, by omega, if_pos hj⟩

/-- The height of a derivation is at most its length. -/
theorem heightAtMost_length (h : Derivation R lines) : HeightAtMost R lines lines.length := by
  classical
  induction h with
  | nil => exact ⟨fun _ => 0, by simp⟩
  | @cons old ps l _ hr hs ih =>
    obtain ⟨level, ih⟩ := ih
    refine ⟨fun a => if a ∈ old then level a else old.length + 1, fun a ha => ?_⟩
    by_cases hold : a ∈ old
    · obtain ⟨hle, qs, hq, hqs⟩ := ih a hold
      refine ⟨by simp [hold]; omega, qs, hq, fun p hp => ?_⟩
      simp [hold, hqs p hp]
    · obtain rfl : a = l := by simpa [hold] using ha
      refine ⟨by simp [hold], ps, hr, fun p hp => ?_⟩
      simpa [hold, hs hp, Nat.lt_succ_iff] using (ih p (hs hp)).1

end Derivation

theorem HeightAtMost.mono {h h' : Nat} (H : HeightAtMost R lines h) (hle : h ≤ h') : HeightAtMost R lines h' :=
  H.imp fun _ H l hl => ⟨Nat.le_trans (H l hl).1 hle, (H l hl).2⟩

/-- The line has a derivation, of any size. -/
def Derivable (R : List Line → Line → Prop) (l : Line) : Prop := ∃ lines, Derivation R lines ∧ l ∈ lines

theorem Derivable.together {ps : List Line} (h : ∀ p ∈ ps, Derivable R p) : ∃ lines, Derivation R lines ∧ ps ⊆ lines := by
  induction ps with
  | nil => exact ⟨[], .nil, by simp⟩
  | cons p ps ih =>
    obtain ⟨⟨a, ha, hp⟩, h⟩ := List.forall_mem_cons.1 h
    obtain ⟨b, hb, hps⟩ := ih h
    exact ⟨a ++ b, ha.append hb, List.cons_subset.2 ⟨by simp [hp], List.subset_append_of_subset_right _ hps⟩⟩

theorem Derivable.infer {ps : List Line} {l : Line} (hr : R ps l) (h : ∀ p ∈ ps, Derivable R p) : Derivable R l :=
  let ⟨lines, hd, hs⟩ := Derivable.together h
  ⟨l :: lines, hd.cons hr hs, .head _⟩

theorem Derivable.induct {P : Line → Prop} {l : Line} (h : Derivable R l)
    (step : ∀ ps l, R ps l → (∀ p ∈ ps, P p) → P l) : P l :=
  let ⟨_, hd, hl⟩ := h
  hd.forall_mem step l hl

end ProofSystems
end

-- DepthHierarchy.LowerBound.Sequent
section
/-!
# A short refutation in the sequent calculus would catch the defender (Proposition 15.4)

If the defender calls a line false, then a few questions make it call a premise false. It never calls an initial line false, but
it has to call the empty line false. The bound is on the number of lines, which is a little stronger than the paper's.
-/
namespace DepthHierarchy
open ProofSystems LK
variable {U : Type} {Φ : CNF U} {𝒟 : Formula U → Prop} {r : ℕ}

namespace Defender
variable (A : Defender Φ 𝒟 r) {Γ Δ : Line U} {K : Set (Formula U)}

/-- The defender never calls the line `Γ` false. -/
def Accepts (Γ : Line U) : Prop := ∀ K, A.Shows K → (Formula.or Γ).neg ∉ K

theorem not_accepts_nil (hr : 1 ≤ r) (h : 𝒟 (.or [])) : ¬A.Accepts [] := by
  intro accepts
  obtain ⟨K, hK⟩ := A.start
  obtain ⟨K, hK, -, decided⟩ := A.move hK [] [.or []] (by simp) hr
  simpa using A.or_true hK h ((decided _ (.head _)).resolve_right (accepts K hK))

/-- Hold the defender to its claim that `Γ` is false, and ask about up to three formulas. -/
theorem ask_about (hr : 4 ≤ r) (hΓ : 𝒟 (.or Γ)) (hK : A.Shows K) (no : (Formula.or Γ).neg ∈ K) (asked : List (Formula U))
    (few : asked.length ≤ 3 := by simp) :
    ∃ K, A.Shows K ∧ (Formula.or Γ).neg ∈ K ∧ (∀ φ ∈ Γ, φ ∉ K) ∧ ∀ φ ∈ asked, φ ∈ K ∨ φ.neg ∈ K := by
  obtain ⟨K, hK, kept, decided⟩ := A.move hK [_] asked (List.forall_mem_singleton.2 no) (by rw [List.length_singleton]; omega)
  exact ⟨K, hK, kept _ (.head _), A.or_false hK hΓ (kept _ (.head _)), decided⟩

variable {A}

/-- Asked about a line that it accepts, the defender calls one of its members true. -/
theorem Accepts.member (h : A.Accepts Δ) (hΔ : 𝒟 (.or Δ)) (hK : A.Shows K) (decided : .or Δ ∈ K ∨ (Formula.or Δ).neg ∈ K) :
    ∃ φ ∈ Δ, φ ∈ K :=
  A.or_true hK hΔ (decided.resolve_right (h K hK))

theorem Accepts.head {φ} (h : A.Accepts (φ :: Γ)) (hΔ : 𝒟 (.or (φ :: Γ))) (hK : A.Shows K)
    (decided : .or (φ :: Γ) ∈ K ∨ (Formula.or (φ :: Γ)).neg ∈ K) (rest : ∀ ψ ∈ Γ, ψ ∉ K) : φ ∈ K := by
  obtain ⟨ψ, hψ, yes⟩ := h.member hΔ hK decided
  exact (List.mem_cons.1 hψ).elim (· ▸ yes) fun hψ => (rest ψ hψ yes).elim

end Defender

end DepthHierarchy
end

-- Shared.Complexity.Math.ListSum
section
/-! Sums over lists (concatenated lists, filtered lists, double sums, sums with a single term), the blocks of a
concatenation, and sections. -/

noncomputable section

namespace Complexity

variable {α β M : Type*} [AddCommMonoid M]

theorem sum_map_flatMap (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l <;> simp [*]

theorem sum_map_filter (l : List α) (p : α → Prop) [DecidablePred p] (f : α → M) :
    ((l.filter fun a => decide (p a)).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a <;> simp [*]

theorem sum_map_comm (l : List α) (l' : List β) (f : α → β → M) :
    (l.map fun a => (l'.map (f a)).sum).sum = (l'.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l <;> simp [*, List.sum_map_add]

theorem sum_map_congr {l : List α} {f g : α → M} (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum :=
  congrArg List.sum (List.map_congr_left h)

/-- Over a duplicate-free list containing `a`, the sum reduces to the term at `a`. -/
theorem sum_map_ite_eq [DecidableEq α] {l : List α} (nodup : l.Nodup) {a : α} (mem : a ∈ l) (f : α → M) :
    (l.map fun b => if b = a then f b else 0).sum = f a := by
  rw [List.sum_map_eq_nsmul_single a _ fun b hb _ => by simp [hb], List.count_eq_one_of_mem nodup mem, if_pos rfl,
    one_nsmul]

theorem sum_map_le_length_mul {l : List α} {f : α → ℕ} {n : ℕ} (h : ∀ a ∈ l, f a ≤ n) :
    (l.map f).sum ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih h.2) h.1

theorem length_flatMap_le {l : List α} {g : α → List β} {n : ℕ} (h : ∀ a ∈ l, (g a).length ≤ n) :
    (l.flatMap g).length ≤ l.length * n :=
  List.length_flatMap.trans_le (sum_map_le_length_mul h)

/-- Extracting one block from a concatenation of lists that all have the same length. -/
theorem take_drop_flatten_ofFn {β : Type} {m L : ℕ} {f : Fin m → List β} (h : ∀ j, (f j).length = L) (j : Fin m) :
    ((List.ofFn f).flatten.drop (j * L)).take L = f j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    induction j using Fin.cases with
    | zero => simp [h]
    | succ j =>
      rw [Fin.val_succ, Nat.succ_mul, Nat.add_comm, ← h 0, List.drop_length_add_append, h 0]
      exact ih (fun _ => h _) j

theorem length_sections (L : List (List α)) : L.sections.length = (L.map List.length).prod := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [List.length_flatMap, ih, Nat.mul_comm]

end Complexity


end
end

-- DepthHierarchy.UpperBound.Outlines
section
/-!
# Outlines of refutations

A short refutation is easier to write, and to translate, as an outline with nested lemmas. To prove a line `Γ`, one may first
prove `Δ, Γ`, and from then on use the lemma `Δ` any number of times. The rules of LK take their premises from the lemmas, and
weakening is implicit. The cost of an outline counts each premise of each rule, so it plays the part of the measure `‖Π‖` of
Section 13: a lift multiplies it by a factor that depends only on the tables.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK
variable {V : Type}

/-- The clauses and the formulas that an outline may use. -/
structure System (V : Type) where
  clauses : Set (Fin 3 → Literal V)
  Allowed : Formula V → Prop
  allowed_lit : ∀ l, Allowed (.lit l)
  allowed_neg : ∀ {φ}, Allowed φ → Allowed φ.neg
  /-- The number of cases that one step of a short argument may distinguish. It matters only in `Short`. -/
  breadth : ℕ
  two_le : 2 ≤ breadth

/-- `Proves S H Γ n`: the line `Γ` follows from the lemmas `H` at cost at most `n`. A lemma `Δ` stands for the line `Δ, Γ`, so the
lemma `[θ]` is the usual premise `θ, Γ` of a rule. -/
inductive Proves (S : System V) : Set (Line V) → Line V → ℕ → Prop
  | share {H Γ a b n} (Δ : Line V) : (∀ φ ∈ Δ, S.Allowed φ) → Proves S H (Δ ++ Γ) a → Proves S (insert Δ H) Γ b →
      a + b + Δ.length ≤ n → Proves S H Γ n
  | earlier {H : Set (Line V)} {Γ Δ n} : Δ ∈ H → Δ ⊆ Γ → 0 < n → Proves S H Γ n
  | clause {H n C} {Γ : Line V} : C ∈ S.clauses → (∀ j, .lit (C j) ∈ Γ) → 0 < n → Proves S H Γ n
  | excludedMiddle {H n} {Γ : Line V} (y : V) : (∀ b, .lit (y, b) ∈ Γ) → 0 < n → Proves S H Γ n
  | cut {H : Set (Line V)} {Γ n} (φ : Formula V) : [φ] ∈ H → [φ.neg] ∈ H → 0 < n → Proves S H Γ n
  | or {H : Set (Line V)} {Γ : Line V} {n θ Θ} : .or Θ ∈ Γ → θ ∈ Θ → [θ] ∈ H → 0 < n → Proves S H Γ n
  | and {H : Set (Line V)} {Γ : Line V} {n Θ} : .and Θ ∈ Γ → (∀ θ ∈ Θ, [θ] ∈ H) → Θ.length < n → Proves S H Γ n

/-- `τ` is refuted by an outline of cost at most `n`, whose formulas are in the class `A` and have size at most `n`. -/
def HasOutline (τ : ThreeCNF) (A : Formula τ.Var → Prop) (n : ℕ) : Prop :=
  ∃ S : System τ.Var, S.clauses = Set.range τ.lit ∧ (∀ φ, S.Allowed φ → A φ ∧ φ.size ≤ n) ∧ Proves S ∅ [] n

namespace Proves
variable {S : System V} {H H' : Set (Line V)} {Γ Γ' Δ : Line V} {a b n n' : ℕ}

theorem pos (h : Proves S H Γ n) : 0 < n := by induction h <;> omega

theorem weaken (h : Proves S H Γ n) (hH : H ⊆ H') (hΓ : Γ ⊆ Γ') (hn : n ≤ n') : Proves S H' Γ' n' := by
  induction h generalizing H' Γ' n' with
  | share Δ allowed _ _ cost ih₁ ih₂ =>
    refine .share Δ allowed (ih₁ hH ?_ le_rfl) (ih₂ (Set.insert_subset_insert hH) hΓ le_rfl) (cost.trans hn)
    exact List.append_subset.2 ⟨List.subset_append_left _ _, List.subset_append_of_subset_right _ hΓ⟩
  | earlier h sub => exact .earlier (hH h) (List.Subset.trans sub hΓ) (by omega)
  | clause h sub => exact .clause h (fun j => hΓ (sub j)) (by omega)
  | excludedMiddle y sub => exact .excludedMiddle y (fun b => hΓ (sub b)) (by omega)
  | cut φ h₁ h₂ => exact .cut φ (hH h₁) (hH h₂) (by omega)
  | or h hθ premise => exact .or (hΓ h) hθ (hH premise) (by omega)
  | and h premises => exact .and (hΓ h) (fun θ hθ => hH (premises θ hθ)) (by omega)

theorem mono (h : Proves S H Γ n) (hn : n ≤ n') : Proves S H Γ n' := h.weaken (fun _ => id) (fun _ => id) hn

/-- Reasoning by cases on the formulas of a proved line `Δ`. -/
theorem byCases (allowed : ∀ φ ∈ Δ, S.Allowed φ) (h : Proves S H (Δ ++ Γ) a)
    (each : ∀ φ ∈ Δ, Proves S (insert [φ] H) Γ b) : Proves S H Γ (a + Δ.length * (b + 1)) := by
  induction Δ generalizing a with
  | nil => simpa using h
  | cons φ Δ ih =>
    rw [List.forall_mem_cons] at allowed each
    have first : Proves S H (Δ ++ Γ) (a + b + 1) :=
      .share [φ] (by simpa using allowed.1) h (each.1.weaken (fun _ => id) (by simp) le_rfl) le_rfl
    exact (ih allowed.2 first each.2).mono (by rw [List.length_cons, Nat.succ_mul]; omega)

/-- Proving many lemmas, one after the other. -/
theorem shareAll {ι : Type} {w : ℕ} (L : ι → Line V) (is : List ι) (allowed : ∀ i ∈ is, ∀ φ ∈ L i, S.Allowed φ)
    (length : ∀ i ∈ is, (L i).length ≤ w) (each : ∀ i ∈ is, Proves S H (L i ++ Γ) a)
    (rest : ∀ H', H ⊆ H' → (∀ i ∈ is, L i ∈ H') → Proves S H' Γ b) : Proves S H Γ (b + is.length * (a + w)) := by
  induction is generalizing H with
  | nil => simpa using rest H (fun _ => id) (by simp)
  | cons i is ih =>
    rw [List.forall_mem_cons] at allowed length each
    have more : H ⊆ insert (L i) H := Set.subset_insert _ _
    refine .share (L i) allowed.1 each.1 (ih allowed.2 length.2
      (fun j hj => (each.2 j hj).weaken more (fun _ => id) le_rfl) fun H' sub all =>
        rest H' (fun _ h => sub (more h)) (List.forall_mem_cons.2 ⟨sub (Set.mem_insert _ _), all⟩)) ?_
    have := length.1
    rw [List.length_cons, Nat.succ_mul]; omega

/-- The ∧-rule in its usual form. -/
theorem andRule {Θ} (h : .and Θ ∈ Γ) (allowed : ∀ θ ∈ Θ, S.Allowed θ) (each : ∀ θ ∈ Θ, Proves S H (θ :: Γ) a) :
    Proves S H Γ (1 + Θ.length * (a + 2)) :=
  (shareAll (w := 1) (fun θ => [θ]) Θ (by simpa using allowed) (by simp) each
    fun _ _ all => .and h all (Nat.lt_succ_self _)).mono (by simp only [Nat.mul_add]; omega)

end Proves

theorem HasOutline.mono {τ : ThreeCNF} {A A' n n'} (h : HasOutline τ A n) (hA : ∀ φ, A φ → A' φ) (hn : n ≤ n') :
    HasOutline τ A' n' := by
  obtain ⟨S, clauses, allowed, proof⟩ := h
  exact ⟨S, clauses, fun φ hφ => ⟨hA φ (allowed φ hφ).1, (allowed φ hφ).2.trans hn⟩, proof.mono hn⟩

end DepthHierarchy.Upper
end

-- DepthHierarchy.UpperBound.ShortArguments
section
/-!
# Short arguments

The derivations of Lemmas 11.3(a) and 13.1 are arguments of a fixed number of steps, each of which distinguishes polynomially many
cases or repeats itself along a chain. `Short S H Γ e` says that `Γ` has an outline of cost `breadth^O(e)`. Each rule below adds a
constant to `e`, so the arguments need no further bookkeeping.

It helps to read a goal `Γ` as "assume that every formula of `Γ` is false, and find a contradiction".
-/
namespace DepthHierarchy.Upper
open ProofSystems LK
variable {V : Type} {S : System V} {H H' : Set (Line V)} {Γ Γ' Δ Θ : Line V} {e : ℕ}

/-- The conjunction of the literals `t`. -/
def term (t : List (Literal V)) : Formula V := .and (t.map .lit)

/-- The line `t̄` of their negations. To add it to a goal is to assume that they are all true. -/
def bar (t : List (Literal V)) : Line V := t.map fun l => .lit (negate l)

@[simp] theorem lit_mem_bar {t : List (Literal V)} {l} : .lit l ∈ bar t ↔ negate l ∈ t := by
  simp only [bar, List.mem_map, Formula.lit.injEq]
  exact ⟨by rintro ⟨l, h, rfl⟩; simpa using h, fun h => ⟨_, h, negate_negate l⟩⟩

theorem neg_term (t : List (Literal V)) : (term t).neg = .or (bar t) := by simp [term, bar]

theorem size_term (t : List (Literal V)) : (term t).size = t.length + 1 := by simp [term, Function.comp_def]

/-- The line is short, and its formulas are allowed. -/
structure Fits (S : System V) (Δ : Line V) : Prop where
  length : Δ.length ≤ S.breadth
  allowed : ∀ φ ∈ Δ, S.Allowed φ

theorem Fits.literals {ι : Type} {is : List ι} (h : is.length ≤ S.breadth) (f : ι → Literal V) :
    Fits S (is.map fun i => .lit (f i)) :=
  ⟨by simpa using h, List.forall_mem_map.2 fun _ _ => S.allowed_lit _⟩

theorem Fits.single {φ} (h : S.Allowed φ) : Fits S [φ] := ⟨Nat.le_of_succ_le S.two_le, by simpa using h⟩

def System.budget (S : System V) (e : ℕ) : ℕ := ((S.breadth + 1) ^ 2) ^ e

theorem System.budget_pos (S : System V) (e : ℕ) : 0 < S.budget e := by unfold budget; positivity

theorem System.budget_succ (S : System V) (e : ℕ) : S.budget (e + 1) = (S.breadth + 1) ^ 2 * S.budget e := pow_succ' _ _

theorem System.budget_step (S : System V) (e : ℕ) {m w : ℕ} (hm : m ≤ S.breadth) (hw : w ≤ S.breadth) :
    S.budget e + m * (S.budget e + w) ≤ S.budget (e + 1) := by
  have h₁ := Nat.mul_le_mul hm (Nat.add_le_add_left (hw.trans (Nat.le_mul_of_pos_right _ (S.budget_pos e))) (S.budget e))
  rw [budget_succ]; nlinarith [Nat.zero_le (S.breadth * S.budget e)]

structure Short (S : System V) (H : Set (Line V)) (Γ : Line V) (e : ℕ) : Prop where
  proves : Proves S H Γ (S.budget e)

namespace Short

theorem weaken (h : Short S H Γ e) (hΓ : Γ ⊆ Γ') : Short S H Γ' e := ⟨h.proves.weaken (fun _ => id) hΓ le_rfl⟩

theorem moreLemmas (h : Short S H Γ e) (hH : H ⊆ H') : Short S H' Γ e := ⟨h.proves.weaken hH (fun _ => id) le_rfl⟩

theorem earlier (h : Δ ∈ H) : Short S H (Δ ++ Γ) e := ⟨.earlier h (by simp) (S.budget_pos e)⟩

theorem clause {C} (h : C ∈ S.clauses) (sub : ∀ j, .lit (C j) ∈ Γ) : Short S H Γ e := ⟨.clause h sub (S.budget_pos e)⟩

theorem excludedMiddle (l : Literal V) (h₁ : .lit l ∈ Γ) (h₂ : .lit (negate l) ∈ Γ) : Short S H Γ e :=
  ⟨.excludedMiddle l.1 (by rcases l with ⟨y, _ | _⟩ <;> rintro (_ | _) <;> assumption) (S.budget_pos e)⟩

theorem share (fits : Fits S Δ) (h : Short S H (Δ ++ Γ) e) (rest : Short S (insert Δ H) Γ e) : Short S H Γ (e + 1) :=
  ⟨.share Δ fits.allowed h.proves rest.proves (by have := S.budget_step e (Nat.le_of_succ_le S.two_le) fits.length; omega)⟩

theorem byCases (fits : Fits S Δ) (h : Short S H (Δ ++ Γ) e) (each : ∀ φ ∈ Δ, Short S (insert [φ] H) Γ e) :
    Short S H Γ (e + 1) :=
  ⟨(h.proves.byCases fits.allowed fun φ hφ => (each φ hφ).proves).mono
    (S.budget_step e fits.length (Nat.le_of_succ_le S.two_le))⟩

theorem succ (h : Short S H Γ e) : Short S H Γ (e + 1) := byCases (Δ := []) ⟨by simp, by simp⟩ h (by simp)

/-- A cut on each formula of `Δ`. -/
theorem cutAll (fits : Fits S Δ) (h : Short S H (Δ ++ Γ) e) (each : ∀ φ ∈ Δ, Short S H (φ.neg :: Γ) e) :
    Short S H Γ (e + 2) :=
  byCases fits h.succ fun φ hφ => share (.single (S.allowed_neg (fits.allowed φ hφ)))
    ((each φ hφ).moreLemmas (Set.subset_insert _ _)) ⟨.cut φ (by simp) (by simp) (S.budget_pos e)⟩

theorem orRule (h : .or Θ ∈ Γ) (sub : Δ ⊆ Θ) (fits : Fits S Δ) (rest : Short S H (Δ ++ Γ) e) : Short S H Γ (e + 1) :=
  byCases fits rest fun _ hφ => ⟨.or h (sub hφ) (Set.mem_insert _ _) (S.budget_pos e)⟩

theorem andRule (h : .and Θ ∈ Γ) (fits : Fits S Θ) (each : ∀ θ ∈ Θ, Short S H (θ :: Γ) e) : Short S H Γ (e + 1) :=
  ⟨(Proves.andRule h fits.allowed fun θ hθ => (each θ hθ).proves).mono
    (le_trans (Nat.add_le_add_right (S.budget_pos e) _) (S.budget_step e fits.length S.two_le))⟩

/-- Prove the literals `t` one by one, and then assume them. -/
theorem establish (t : List (Literal V)) (length : t.length ≤ S.breadth) (each : ∀ l ∈ t, Short S H (.lit l :: Γ) e)
    (rest : Short S H (bar t ++ Γ) e) : Short S H Γ (e + 2) :=
  cutAll (.literals length negate) rest (List.forall_mem_map.2 fun l hl => by simpa using each l hl)

/-- Induction along a chain. The lines `L i x` of one round are the lemmas of the next. -/
theorem rounds {ι : Type} [Fintype ι] {q : ℕ} (L : Fin (q + 1) → ι → Line V) (hq : q < S.breadth)
    (hι : Fintype.card ι ≤ S.breadth ^ 2) (fits : ∀ i x, Fits S (L i x)) (base : ∀ x, Short S H (L 0 x ++ Γ) e)
    (step : ∀ (i : Fin q) H', H ⊆ H' → (∀ x, L i.castSucc x ∈ H') → ∀ x, Short S H' (L i.succ x ++ Γ) e) (x : ι) :
    Short S H (L (Fin.last q) x ++ Γ) (e + 2) := by
  have round : ∀ i H n, (∀ z, Short S H (L i z ++ Γ) e) →
      (∀ H', H ⊆ H' → (∀ z, L i z ∈ H') → Proves S H' (L (Fin.last q) x ++ Γ) n) →
      Proves S H (L (Fin.last q) x ++ Γ) (n + Fintype.card ι * (S.budget e + S.breadth)) := fun i H n each rest => by
    simpa using Proves.shareAll (L i) Finset.univ.toList (fun z _ => (fits i z).allowed) (fun z _ => (fits i z).length)
      (fun z _ => ((each z).weaken fun φ => by simp only [List.mem_append]; tauto).proves)
      fun H' sub all => rest H' sub fun z => all z (by simp)
  have upTo : ∀ (i : Fin (q + 1)) n, (∀ H', H ⊆ H' → (∀ z, L i z ∈ H') → Proves S H' (L (Fin.last q) x ++ Γ) n) →
      Proves S H (L (Fin.last q) x ++ Γ) (n + (i + 1) * (Fintype.card ι * (S.budget e + S.breadth))) := fun i => by
    induction i using Fin.induction with
    | zero => exact fun n rest => by simpa using round 0 H n base rest
    | succ i ih =>
      refine fun n rest => (ih _ fun H' sub all =>
        round i.succ H' n (step i H' sub all) fun H'' sub' => rest H'' fun _ h => sub' (sub h)).mono (le_of_eq ?_)
      simp only [Fin.val_castSucc, Fin.val_succ]; ring
  refine ⟨(upTo (Fin.last q) 1 fun H' _ all => .earlier (all x) (by simp) Nat.one_pos).mono ?_⟩
  calc 1 + (q + 1) * (Fintype.card ι * (S.budget e + S.breadth))
      = 1 * 1 + Fintype.card ι * ((q + 1) * (S.budget e + S.breadth)) := by ring
    _ ≤ (S.breadth + 1) ^ 2 * S.budget e + (S.breadth + 1) ^ 2 * ((q + 1) * (S.budget e + S.breadth)) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.pow_pos (Nat.succ_pos _)) (S.budget_pos e))
        (Nat.mul_le_mul_right _ (hι.trans (Nat.pow_le_pow_left (Nat.le_succ _) 2)))
    _ ≤ S.budget (e + 2) := by
      rw [← Nat.mul_add, S.budget_succ]; exact Nat.mul_le_mul_left _ (S.budget_step e hq le_rfl)

/-- A split clause can be used as it was before it was split: one of its literals is true. -/
theorem splitCases {m : ℕ} {aux : Fin (m + 1) → V} {ℓ : Fin m → Literal V} (hm : m < S.breadth)
    (pieces : ∀ piece, split aux ℓ piece ∈ S.clauses) (each : ∀ j, Short S H (.lit (negate (ℓ j)) :: Γ) e) :
    Short S H Γ (e + 6) := by
  have none : Short S H (.lit (aux (Fin.last m), false) :: Γ) (e + 4) := by
    refine rounds (ι := Unit) (fun j _ => [.lit (aux j, false)]) hm (Nat.pow_pos (by omega))
      (fun _ _ => .single (S.allowed_lit _)) (fun _ => clause (pieces .first) (by simp [split])) (fun j H' sub all _ => ?_) ()
    refine establish [(aux j.castSucc, false), negate (ℓ j)] S.two_le ?_
      (clause (pieces (.step j)) (by simp [split, Fin.forall_fin_succ]))
    simp only [List.forall_mem_cons]
    exact ⟨earlier (all ()), ((each j).moreLemmas sub).weaken (List.cons_subset_cons _ (by simp)), by simp⟩
  exact establish [(aux (Fin.last m), false)] (Nat.le_of_succ_le S.two_le) (by simpa using none)
    (clause (pieces .last) (by simp [split]))

end Short
end DepthHierarchy.Upper
end

-- DepthHierarchy.UpperBound.Ordering
section
/-!
# Resolution refutes the ordering principle quickly (Lemma 11.3(a))

The points are eliminated one at a time. If the point `i` is below `b`, then so is any point below `i`.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK
variable {m : ℕ}

/-- Resolution on the clauses of `OP m`. -/
def resolution (m : ℕ) : System (OP.Var m) where
  clauses := Set.range (OP.lit m)
  Allowed φ := ∃ l, φ = .lit l
  allowed_lit l := ⟨l, rfl⟩
  allowed_neg := by rintro _ ⟨l, rfl⟩; exact ⟨_, Formula.neg_lit l⟩
  breadth := m + 2
  two_le := by omega

/-- Some point that is not among the first `i` precedes `b`. -/
def preceded (i : Fin (m + 1)) (b : Fin m) : Line (OP.Var m) :=
  ((List.finRange m).filter fun a => i.val ≤ a.val).map fun a => .lit (.precedes a b, true)

theorem mem_preceded {i : Fin (m + 1)} {b φ} : φ ∈ preceded i b ↔ ∃ a : Fin m, i.val ≤ a.val ∧ .lit (.precedes a b, true) = φ := by
  simp [preceded]

theorem fits_preceded (i : Fin (m + 1)) (b) : Fits (resolution m) (preceded i b) :=
  .literals ((List.length_filter_le _ _).trans (by simp [resolution])) _

theorem eliminate_point {H} (i : Fin m) (known : ∀ b, preceded i.castSucc b ∈ H) (b : Fin m) :
    Short (resolution m) H (preceded i.succ b) 4 := by
  -- Some point `a ≥ i` precedes `b`, and there is nothing to do unless `a = i`.
  refine .cutAll (fits_preceded _ _) (.earlier (known b)) fun φ hφ => ?_
  obtain ⟨a, ha, rfl⟩ := mem_preceded.1 hφ
  obtain rfl | later : a = i ∨ i < a := by rw [Fin.val_castSucc] at ha; omega
  · -- Some point `c ≥ a` precedes `a`. It is not `a` itself, and it precedes `b`.
    refine .cutAll (fits_preceded _ _) (.earlier (known a)) fun ψ hψ => ?_
    obtain ⟨c, hc, rfl⟩ := mem_preceded.1 hψ
    obtain rfl | later : c = a ∨ a < c := by rw [Fin.val_castSucc] at hc; omega
    · exact .clause ⟨.irreflexive c, rfl⟩ (by simp [OP.lit])
    · exact .clause ⟨.transitive c a b, rfl⟩ (by simp [OP.lit, Fin.forall_fin_succ, mem_preceded, later])
  · exact .excludedMiddle (.precedes a b, true) (.tail _ (mem_preceded.2 ⟨a, later, rfl⟩)) (by simp)

/-- **Lemma 11.3(a).** -/
theorem ordering_outline (hm : 0 < m) : HasOutline (OP m) (Depth 0) ((m + 3) ^ 16) := by
  have few : m < (resolution m).breadth := by simp [resolution]
  have start : ∀ b, Short (resolution m) ∅ (preceded 0 b ++ []) 6 := fun b =>
    .splitCases (e := 0) (aux := .aux b) (ℓ := fun a => (.precedes a b, true)) few (fun piece => ⟨.notMinimal b piece, rfl⟩)
      fun a => .excludedMiddle (.precedes a b, true) (by simp [mem_preceded]) (.head _)
  have none : Short (resolution m) ∅ (preceded (Fin.last m) ⟨0, hm⟩ ++ []) 8 :=
    .rounds preceded few (by simp only [Fintype.card_fin]; nlinarith) fits_preceded start
      (fun i _ _ known b => (eliminate_point i known b).succ.succ.weaken (by simp)) _
  refine ⟨resolution m, rfl, ?_, (none.weaken fun φ hφ => ?_).proves.mono (le_of_eq (pow_mul (m + 3) 2 8).symm)⟩
  · rintro _ ⟨l, rfl⟩
    exact ⟨.lit l, (Formula.size_lit l).trans_le (Nat.pow_pos (by omega))⟩
  · obtain ⟨a, ha, -⟩ := mem_preceded.1 (List.append_nil _ ▸ hφ)
    exact absurd a.isLt (not_lt.2 ha)

end DepthHierarchy.Upper
end

-- DepthHierarchy.UpperBound.HiddenValues
section
/-!
# A wide term reads the value (Lemma 13.1)

A term of `q + 1` literals can say that a row is uncolored and holds a given value. Short arguments with such terms pass facts about
the uncolored rows along the chains, and conclude that each variable has exactly one hidden value, and that these values
satisfy `τ`. A number such as the 14 in `Short S H Γ (e + 14)` adds up the steps of the argument, and all that matters is that it is
constant.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK Lift
variable {τ : ThreeCNF} {q K e : ℕ} {S : System (Var τ q K)} {H : Set (Line (Var τ q K))} {Γ : Line (Var τ q K)}

/-- The `q` literals which say that row `r` of the table `X` is uncolored. -/
def uncolored (X : Table τ q) (r : Fin K) : List (Literal (Var τ q K)) := (List.finRange q).map fun w => (.color X r w, false)

@[simp] theorem length_uncolored (X : Table τ q) (r : Fin K) : (uncolored X r).length = q := by simp [uncolored]

/-- For some row `r`, all the literals `t r` are true. -/
def someRow {V : Type} (t : Fin K → List (Literal V)) : Line V := (List.finRange K).map fun r => term (t r)

/-- The line `P(ℓ)`: the literal `ℓ` of `τ` is true in some uncolored row of the table of its variable. -/
def hidden (q K : ℕ) (ℓ : Literal τ.Var) : Line (Var τ q K) := someRow fun r => (.value ℓ.1 r, ℓ.2) :: uncolored (.ofVar ℓ.1) r

/-- The system has the clauses of the lift, and terms of `q + 1` literals. -/
structure WideTerms (S : System (Var τ q K)) : Prop where
  clause : ∀ c, Lift.lit c ∈ S.clauses
  allowed : ∀ t, t.length ≤ q + 1 → S.Allowed (term t)
  shares : 0 < q
  rows : 2 * q < K
  breadth : K < S.breadth

/-- Two different rows of `X` are not both uncolored. -/
def AtMostOne (S : System (Var τ q K)) (X : Table τ q) (e : ℕ) : Prop :=
  ∀ H Γ (r r' : Fin K), r ≠ r' → Short S H (bar (uncolored X r ++ uncolored X r') ++ Γ) e

/-- If the variable `p` is true, clauses copy the literals `t` to the literals `t'`. -/
def Copies (S : System (Var τ q K)) (p : Var τ q K) (t t' : List (Literal (Var τ q K))) : Prop :=
  ∀ l' ∈ t', ∃ l ∈ t, ![(p, false), negate l, l'] ∈ S.clauses

theorem table_zero (ch : Chain τ) : ch.table (0 : Fin (q + 1)) = ch.source := by simp [Chain.table]

theorem negate_holds (c : τ.Clause) (j) (i : Fin (q + 1)) (r : Fin K) (b) : negate (holds c j i r b) = holds c j i r (!b) := by
  induction i using Fin.cases with
  | zero => cases b <;> simp [holds]
  | succ i => simp [holds]

namespace WideTerms
variable (hS : WideTerms S) {t : Fin K → List (Literal (Var τ q K))}
include hS

theorem table_last (ch : Chain τ) : ch.table (Fin.last q) = ch.target := by simp [Chain.table, hS.shares.ne']

theorem le_breadth {n : ℕ} (h : n ≤ 2 * q + 1) : n ≤ S.breadth := h.trans (le_trans hS.rows hS.breadth.le)

theorem fits (wide : ∀ r, (t r).length ≤ q + 1) : Fits S (someRow t) :=
  ⟨by simpa [someRow] using hS.breadth.le, List.forall_mem_map.2 fun r _ => hS.allowed _ (wide r)⟩

/-- To use "some row", consider each row in turn. -/
theorem rowCases (wide : ∀ r, (t r).length ≤ q + 1) (h : Short S H (someRow t ++ Γ) e)
    (each : ∀ r, Short S H (bar (t r) ++ Γ) e) : Short S H Γ (e + 3) :=
  .cutAll (hS.fits wide) h.succ <| List.forall_mem_map.2 fun r _ =>
    .orRule (Θ := bar (t r)) (by simp [neg_term]) (fun _ => id) (.literals (hS.le_breadth (by have := wide r; omega)) negate)
      ((each r).weaken fun φ => by simp only [List.mem_append, List.mem_cons]; tauto)

/-- To prove "some row", name the row. -/
theorem thisRow (wide : ∀ r, (t r).length ≤ q + 1) (goal : someRow t ⊆ Γ) (r : Fin K)
    (each : ∀ l ∈ t r, Short S H (.lit l :: Γ) e) : Short S H Γ (e + 1) :=
  .andRule (goal (List.mem_map.2 ⟨r, List.mem_finRange r, rfl⟩)) (.literals (hS.le_breadth (by have := wide r; omega)) id)
    (List.forall_mem_map.2 each)

/-- Every row has a partner. -/
theorem partnerCases (ch i forward r) (each : ∀ s, Short S H (.lit (partner ch i forward r s, false) :: Γ) e) :
    Short S H Γ (e + 6) :=
  .splitCases hS.breadth (fun piece => hS.clause (.somePartner ch i forward r piece)) each

/-! ## At most one row is uncolored -/

theorem atMostOne_root : AtMostOne S .root e := by
  have colored : ∀ {H Γ} (r : Fin K), r.val ≠ 0 → bar (uncolored .root r) ⊆ Γ → Short S H Γ e := fun r hr sub =>
    .clause (hS.clause (.root r ⟨r % q, Nat.mod_lt _ hS.shares⟩)) fun _ => sub (by simp [Lift.lit, uncolored, hr])
  intro H Γ r r' ne
  obtain hr | hr : r.val ≠ 0 ∨ r'.val ≠ 0 := by omega
  · exact colored r hr (by simp [bar])
  · exact colored r' hr (by simp [bar])

/-- Two uncolored rows would have two uncolored partners in the table before. -/
theorem atMostOne_target (ch : Chain τ) (h : AtMostOne S ch.source (e + 14)) : AtMostOne S ch.target (e + 16) := by
  intro H Γ r r' ne
  rw [← hS.table_last]
  refine Short.rounds (ι := {p : Fin K × Fin K // p.1 ≠ p.2})
    (fun i p => bar (uncolored (ch.table i) p.1.1 ++ uncolored (ch.table i) p.1.2)) (hS.le_breadth (by omega))
    ((Fintype.card_subtype_le _).trans (by simpa [sq] using Nat.mul_le_mul hS.breadth.le hS.breadth.le))
    (fun _ _ => .literals (hS.le_breadth (by simp; omega)) negate) (fun p => table_zero (q := q) ch ▸ h H Γ _ _ p.2) ?_ ⟨(r, r'), ne⟩
  rintro i H' - before ⟨⟨s, s'⟩, ne⟩
  refine hS.partnerCases ch i false s fun r => hS.partnerCases ch i false s' fun r' => ?_
  by_cases same : r = r'
  · exact .clause (hS.clause (.onePartner ch i true r s s' ne)) (by simp [Lift.lit, Fin.forall_fin_succ, partner, same])
  refine .establish (uncolored (ch.table i.castSucc) r ++ uncolored (ch.table i.castSucc) r') (hS.le_breadth (by simp; omega))
    (List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun w _ => ?_, List.forall_mem_map.2 fun w _ => ?_⟩)
    (.earlier (before ⟨(r, r'), same⟩))
  · exact .clause (hS.clause (.sameColor ch i r s w true)) (by simp [Lift.lit, Fin.forall_fin_succ, partner, uncolored])
  · exact .clause (hS.clause (.sameColor ch i r' s' w true)) (by simp [Lift.lit, Fin.forall_fin_succ, partner, uncolored])

/-- **Lemma 13.1(a)**, for the table of a variable. -/
theorem atMostOne_var (y : τ.Var) : AtMostOne S (.ofVar y) (e + 16) := hS.atMostOne_target (.toVar y) hS.atMostOne_root

/-- **Lemma 13.1(a)**, for the table of a clause. -/
theorem atMostOne_clause (c : τ.Clause) : AtMostOne S (.ofClause c) (e + 18) :=
  hS.atMostOne_target (.toClause c 0) (hS.atMostOne_var _)

/-! ## Following the uncolored row along a chain -/

/-- Equation (13.2). A property that the matchings copy passes from some row of the first table to some row of the last. -/
theorem transport (ch : Chain τ) (t : Fin (q + 1) → Fin K → List (Literal (Var τ q K))) (wide : ∀ i r, (t i r).length ≤ q + 1)
    (copies : ∀ (i : Fin q) r s, Copies S (.matched ch i r s) (t i.castSucc r) (t i.succ s))
    (start : Short S H (someRow (t 0) ++ Γ) (e + 10)) : Short S H (someRow (t (Fin.last q)) ++ Γ) (e + 12) := by
  refine Short.rounds (ι := Unit) (fun i _ => someRow (t i)) (hS.le_breadth (by omega)) (Nat.pow_pos (hS.le_breadth (by omega)))
    (fun i _ => hS.fits (wide i)) (fun _ => start) (fun i H' _ before _ => ?_) ()
  refine hS.rowCases (wide i.castSucc) (.earlier (before ())) fun r => hS.partnerCases ch i true r fun s =>
    hS.thisRow (wide i.succ) (fun φ hφ => by simp [hφ]) s fun l' hl' => ?_
  obtain ⟨l, hl, copy⟩ := copies i r s l' hl'
  exact .clause copy (by simp [Fin.forall_fin_succ, partner, hl])

theorem copies_uncolored (ch : Chain τ) (i : Fin q) (r s : Fin K) :
    Copies S (.matched ch i r s) (uncolored (ch.table i.castSucc) r) (uncolored (ch.table i.succ) s) :=
  List.forall_mem_map.2 fun w hw => ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩, hS.clause (.sameColor ch i r s w false)⟩

/-- The table of a variable has an uncolored row, because the root table has one. -/
theorem some_uncolored (y : τ.Var) : Short S H (someRow (uncolored (.ofVar y)) ++ Γ) (e + 12) := by
  rw [show Table.ofVar y = _ from (hS.table_last (.toVar y)).symm]
  refine hS.transport (.toVar y) (fun i => uncolored ((Chain.toVar y).table i)) (by simp) (hS.copies_uncolored _) ?_
  have first : 0 < K := Nat.zero_lt_of_lt hS.rows
  refine hS.thisRow (t := uncolored .root) (by simp) (by simp [table_zero, Chain.source]) ⟨0, first⟩
    (List.forall_mem_map.2 fun w _ => .clause (hS.clause (.root ⟨0, first⟩ w)) (by simp [Lift.lit]))

/-- **Lemma 13.1(b).** Each variable receives a value. -/
theorem has_value (y : τ.Var) (goal : ∀ b, hidden q K (y, b) ⊆ Γ) : Short S H Γ (e + 15) := by
  refine hS.rowCases (by simp) (hS.some_uncolored y) fun r => ?_
  have read : ∀ b, Short S H (.lit (.value y r, !b) :: (bar (uncolored (.ofVar y) r) ++ Γ)) (e + 10) := fun b =>
    hS.thisRow (t := fun r => (.value y r, b) :: uncolored (.ofVar y) r) (by simp) (fun φ hφ => by simp [goal b hφ]) r
      fun l hl => .excludedMiddle l (.head _) (by obtain rfl | hl := List.mem_cons.1 hl <;> simp [*])
  exact .establish [(.value y r, true)] (hS.le_breadth (by simp)) (by simpa using read false) (read true)

/-- If the `j`th literal of `c` is false, then some uncolored row of the table of `c` has 0 in column `j`. -/
theorem false_column (c : τ.Clause) (j : Fin 3) (goal : hidden q K (τ.lit c j) ⊆ Γ)
    (each : ∀ r, Short S H (bar (holds c j (Fin.last q) r false :: uncolored (.ofClause c) r) ++ Γ) (e + 17)) :
    Short S H Γ (e + 20) := by
  rw [show Table.ofClause c = _ from (hS.table_last (.toClause c j)).symm] at each
  refine hS.rowCases (by simp) (hS.transport (.toClause c j)
    (fun i r => holds c j i r false :: uncolored ((Chain.toClause c j).table i) r) (by simp) (fun i r s => ?_) ?_) each
  · refine List.forall_mem_cons.2 ⟨⟨_, .head _, ?_⟩, fun l' hl' => ?_⟩
    · rw [negate_holds]; exact hS.clause (.sameValue c j i r s false)
    · exact (hS.copies_uncolored _ i r s l' hl').imp fun l hl => ⟨.tail _ hl.1, hl.2⟩
  · refine hS.has_value (τ.lit c j).1 fun b => ?_
    obtain rfl | rfl : b = (τ.lit c j).2 ∨ b = !(τ.lit c j).2 := by cases b <;> simp
    · exact List.subset_append_of_subset_right _ goal
    · exact List.subset_append_of_subset_left _ (by simp [hidden, holds, table_zero, Chain.source])

/-- **Lemma 13.1(c).** The hidden values satisfy each clause, since they meet in the one uncolored row of its table. -/
theorem satisfies (c : τ.Clause) (goal : ∀ j, hidden q K (τ.lit c j) ⊆ Γ) : Short S H Γ (e + 27) := by
  refine hS.false_column c 0 (goal 0) fun r₀ => hS.false_column c 1 (fun φ hφ => by simp [goal 1 hφ]) fun r₁ =>
    hS.false_column c 2 (fun φ hφ => by simp [goal 2 hφ]) fun r₂ => ?_
  obtain ⟨rfl, rfl⟩ | ne | ne : (r₀ = r₁ ∧ r₀ = r₂) ∨ r₀ ≠ r₁ ∨ r₀ ≠ r₂ := by omega
  · exact .clause (hS.clause (.row c r₀)) (by simp [Lift.lit, Fin.forall_fin_succ, negate_holds])
  all_goals
    refine (hS.atMostOne_clause c H Γ _ _ ne).weaken fun φ => ?_
    simp only [bar, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    rintro ((h | h) | h) <;> simp only [h, true_or, or_true]

/-- **Lemma 13.1(d).** No variable receives both values. -/
theorem one_value (ℓ : Literal τ.Var) {φ ψ} (hφ : φ ∈ hidden q K ℓ) (hψ : ψ ∈ hidden q K (negate ℓ)) :
    Short S H (φ.neg :: ψ.neg :: Γ) (e + 18) := by
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hφ
  obtain ⟨r', -, rfl⟩ := List.mem_map.1 hψ
  rw [neg_term, neg_term]
  refine .orRule (.tail _ (.head _)) (List.Subset.refl _) (.literals (hS.le_breadth (by simp; omega)) negate) ?_
  refine .orRule (List.mem_append_right _ (.head _)) (List.Subset.refl _) (.literals (hS.le_breadth (by simp; omega)) negate) ?_
  by_cases same : r = r'
  · exact .excludedMiddle (.value ℓ.1 r, ℓ.2) (by simp [same]) (by simp)
  · refine (hS.atMostOne_var ℓ.1 H Γ r r' same).weaken fun φ => ?_
    simp only [bar, negate_fst, List.map_append, List.map_cons, List.mem_append, List.mem_cons]
    rintro ((h | h) | h) <;> simp only [h, true_or, or_true]

end WideTerms
end DepthHierarchy.Upper
end

-- DepthHierarchy.UpperBound.Substitution
section
/-!
# Repeating a refutation on the hidden values

Suppose that each literal `ℓ` is expressed by the disjunction of the formulas `P ℓ`. Then it is also expressed by the conjunction of
the negations of the formulas `P ¬ℓ`. We substitute the first form inside a disjunction and the second inside a conjunction, so that
its top gate merges with the gate above it. This is the translation of Lemma 13.2.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK
variable {V W : Type} (P : Literal V → Line W)

/-- The inputs that take the place of `φ` in a disjunction (`true`), or in a conjunction (`false`). -/
def subst : (inOr : Bool) → (φ : Formula V) → Line W
  | true, .lit ℓ => P ℓ
  | false, .lit ℓ => (P (negate ℓ)).map Formula.neg
  | _, .or Θ => [.or (Θ.map (subst true)).flatten]
  | _, .and Θ => [.and (Θ.map (subst false)).flatten]

variable {P}

@[simp] theorem subst_true_lit (ℓ) : subst P true (.lit ℓ) = P ℓ := by simp [subst]
@[simp] theorem subst_false_lit (ℓ) : subst P false (.lit ℓ) = (P (negate ℓ)).map Formula.neg := by simp [subst]
@[simp] theorem subst_or (b Θ) : subst P b (.or Θ) = [.or (Θ.flatMap (subst P true))] := by simp [subst, List.flatMap_def]
@[simp] theorem subst_and (b Θ) : subst P b (.and Θ) = [.and (Θ.flatMap (subst P false))] := by simp [subst, List.flatMap_def]

theorem subst_neg (b : Bool) (φ : Formula V) : subst P b φ.neg = (subst P (!b) φ).map Formula.neg := by
  induction φ using Formula.induction generalizing b with
  | lit ℓ => cases b <;> simp
  | or Θ ih => simpa [List.flatMap_map, List.map_flatMap] using List.flatMap_congr fun θ hθ => ih θ hθ false
  | and Θ ih => simpa [List.flatMap_map, List.map_flatMap] using List.flatMap_congr fun θ hθ => ih θ hθ true

/-- The substitution adds only the levels of the formulas in `P`. -/
theorem depth_subst {d k} (hP : ∀ ℓ, ∀ t ∈ P ℓ, DepthFanIn 0 k t) {φ} (h : Depth d φ) (b) : ∀ ψ ∈ subst P b φ, DepthFanIn d k ψ := by
  induction h generalizing b with
  | lit ℓ =>
    cases b
    · simpa using fun t ht => (hP (negate ℓ) t ht).neg.mono (Nat.zero_le _) le_rfl
    · simpa using fun t ht => (hP ℓ t ht).mono (Nat.zero_le _) le_rfl
  | or _ ih => simpa using DepthFanIn.or (List.forall_mem_flatMap.2 fun θ hθ => ih θ hθ true)
  | and _ ih => simpa using DepthFanIn.and (List.forall_mem_flatMap.2 fun θ hθ => ih θ hθ false)

theorem size_subst {z : ℕ} (hz : 0 < z) (hP : ∀ ℓ, ((P ℓ).map Formula.size).sum ≤ z) (b) (φ : Formula V) :
    ((subst P b φ).map Formula.size).sum ≤ z * φ.size := by
  induction φ using Formula.induction generalizing b with
  | lit ℓ => cases b <;> simpa [Function.comp_def] using hP _
  | or Θ ih | and Θ ih =>
    simp only [subst_or, subst_and, List.map_singleton, List.sum_singleton, Formula.size_or, Formula.size_and]
    rw [Complexity.sum_map_flatMap, mul_add_one, ← List.sum_map_mul_left]
    exact add_le_add (List.sum_le_sum fun θ hθ => ih θ hθ _) hz

/-- The system `S'` has short arguments that the lines `P ℓ` behave like the literals of a solution of the clauses of `S`. -/
structure Reads (S : System V) (S' : System W) (P : Literal V → Line W) (e : ℕ) : Prop where
  length : ∀ ℓ, (P ℓ).length ≤ S'.breadth
  allowed : ∀ φ, S.Allowed φ → ∀ b, ∀ ψ ∈ subst P b φ, S'.Allowed ψ
  has_value : ∀ {H Γ} y, (∀ b, P (y, b) ⊆ Γ) → Short S' H Γ e
  satisfies : ∀ {H Γ}, ∀ C ∈ S.clauses, (∀ j, P (C j) ⊆ Γ) → Short S' H Γ e
  one_value : ∀ {H Γ} ℓ, ∀ t ∈ P ℓ, ∀ t' ∈ P (negate ℓ), Short S' H (t.neg :: t'.neg :: Γ) e

namespace Reads
variable {S : System V} {S' : System W} {e : ℕ} (R : Reads S S' P e)
include R

theorem length_subst (b φ) : (subst P b φ).length ≤ S'.breadth := by
  have := Nat.le_of_succ_le S'.two_le
  cases φ <;> cases b <;> simp [R.length, this]

theorem length_line (b) (Δ : Line V) : (Δ.flatMap (subst P b)).length ≤ Δ.length * S'.breadth :=
  Complexity.length_flatMap_le fun φ _ => R.length_subst b φ

theorem fits {φ} (h : S.Allowed φ) (b) : Fits S' (subst P b φ) := ⟨R.length_subst b φ, R.allowed φ h b⟩

/-- Equation (13.3). The disjunctive form implies each part of the conjunctive form. -/
theorem dual {φ ψ H Γ} (allowed : S.Allowed φ) (h : subst P true φ ∈ H) (hψ : ψ ∈ subst P false φ) :
    Short S' H (ψ :: Γ) (e + 2) := by
  cases φ with
  | lit ℓ =>
    obtain ⟨t', ht', rfl⟩ := List.mem_map.1 (subst_false_lit ℓ ▸ hψ)
    exact .cutAll (R.fits allowed true) (.earlier h) fun t ht => R.one_value ℓ t (by simpa using ht) t' ht'
  | or Θ | and Θ => exact .earlier (Δ := [ψ]) (by simp_all)

/-- Every inference becomes a short argument, so the cost grows by a factor that does not depend on the outline. -/
theorem translate {H Γ n} (h : Proves S H Γ n) {H' : Set (Line W)}
    (lemmas : ∀ Δ ∈ H, (∀ φ ∈ Δ, S.Allowed φ) ∧ Δ.flatMap (subst P true) ∈ H') :
    Proves S' H' (Γ.flatMap (subst P true)) (n * S'.budget (e + 4)) := by
  have short : ∀ {H' Γ n}, 0 < n → Short S' H' Γ (e + 4) → Proves S' H' Γ (n * S'.budget (e + 4)) :=
    fun pos h => h.proves.mono (Nat.le_mul_of_pos_left _ pos)
  have mem : ∀ {φ} {Γ : Line V}, φ ∈ Γ → subst P true φ ⊆ Γ.flatMap (subst P true) := fun h _ => List.mem_flatMap_of_mem h
  have large : 1 + S'.breadth * (S'.budget (e + 3) + 2) ≤ S'.budget (e + 4) :=
    le_trans (Nat.add_le_add_right (S'.budget_pos _) _) (S'.budget_step _ le_rfl S'.two_le)
  induction h generalizing H' with
  | @share H Γ a b n Δ allowed _ _ cost ih₁ ih₂ =>
    refine .share (Δ.flatMap (subst P true)) (List.forall_mem_flatMap.2 fun φ hφ => R.allowed φ (allowed φ hφ) true)
      (List.flatMap_append ▸ ih₁ lemmas) (ih₂ fun E hE => ?_) ?_
    · obtain rfl | hE := Set.mem_insert_iff.1 hE
      · exact ⟨allowed, Set.mem_insert _ _⟩
      · exact ⟨(lemmas E hE).1, Set.mem_insert_of_mem _ (lemmas E hE).2⟩
    · have : S'.breadth ≤ S'.budget (e + 4) := by rw [Nat.mul_add] at large; omega
      linarith [R.length_line true Δ, Nat.mul_le_mul_left Δ.length this, Nat.mul_le_mul_right (S'.budget (e + 4)) cost]
  | earlier h sub pos =>
    exact short pos ((Short.earlier (Γ := []) (lemmas _ h).2).weaken
      (List.append_subset.2 ⟨List.forall_mem_flatMap.2 fun φ hφ => mem (sub hφ), by simp⟩))
  | clause h sub pos => exact short pos (R.satisfies _ h fun j => by simpa using mem (sub j)).succ.succ.succ.succ
  | excludedMiddle y sub pos => exact short pos (R.has_value y fun b => by simpa using mem (sub b)).succ.succ.succ.succ
  | cut φ h₁ h₂ pos =>
    obtain ⟨allowed, h₁⟩ : S.Allowed φ ∧ subst P true φ ∈ H' := by simpa using lemmas _ h₁
    refine short pos (.cutAll (R.fits (S.allowed_neg allowed) true) (.earlier (by simpa using (lemmas _ h₂).2)) ?_)
    rw [subst_neg]
    exact List.forall_mem_map.2 fun ψ hψ => by rw [Formula.neg_neg]; exact R.dual allowed h₁ hψ
  | @or H Γ n θ Θ h hθ premise pos =>
    obtain ⟨allowed, premise⟩ : S.Allowed θ ∧ subst P true θ ∈ H' := by simpa using lemmas _ premise
    exact short pos (.orRule (mem h (by simp)) (mem hθ) (R.fits allowed true) (.earlier premise))
  | @and H Γ n Θ h premises cost =>
    have premises : ∀ θ ∈ Θ, S.Allowed θ ∧ subst P true θ ∈ H' := fun θ hθ => by simpa using lemmas _ (premises θ hθ)
    refine (Proves.andRule (Θ := Θ.flatMap (subst P false)) (mem h (by simp))
      (List.forall_mem_flatMap.2 fun θ hθ => R.allowed θ (premises θ hθ).1 false)
      (List.forall_mem_flatMap.2 fun θ hθ ψ hψ => (R.dual (premises θ hθ).1 (premises θ hθ).2 hψ).succ.proves)).mono ?_
    linarith [Nat.mul_le_mul_right (S'.budget (e + 3) + 2) (R.length_line false Θ), Nat.mul_le_mul_left Θ.length large,
      Nat.mul_le_mul_right (S'.budget (e + 4)) (show Θ.length + 1 ≤ n from cost), S'.budget_pos (e + 4), Nat.zero_le Θ.length]

end Reads
end DepthHierarchy.Upper
end

-- Shared.ProofSystems.Derivation.Cost
section
/-!
# Building derivations of bounded size

Each line has a `weight`: 1 if lines are counted, or its number of symbols or monomials.
-/
namespace ProofSystems
variable {Line Line' : Type} {R : List Line → Line → Prop} {weight : Line → Nat} {given : List Line} {l p q : Line} {a b : Nat}

/-- Any derivation that contains the lines `given` can be continued to `l` by lines of total weight at most `cost`. -/
def DerivableAtCost (R : List Line → Line → Prop) (weight : Line → Nat) (given : List Line) (l : Line) (cost : Nat) : Prop :=
  ∀ old, Derivation R old → given ⊆ old →
    ∃ new, Derivation R new ∧ old ⊆ new ∧ l ∈ new ∧ (new.map weight).sum ≤ (old.map weight).sum + cost

namespace DerivableAtCost

theorem of_mem (h : l ∈ given) : DerivableAtCost R weight given l 0 :=
  fun old hd hs => ⟨old, hd, List.Subset.refl _, hs h, Nat.le_refl _⟩

theorem mono (h : DerivableAtCost R weight given l a) (hab : a ≤ b) : DerivableAtCost R weight given l b :=
  fun old hd hs => (h old hd hs).imp fun _ ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, by omega⟩

theorem infer {ps : List Line} (hr : R ps l) (hps : ps ⊆ given) : DerivableAtCost R weight given l (weight l) :=
  fun old hd hs => ⟨l :: old, hd.cons hr (List.Subset.trans hps hs), by simp, .head _, by simp; omega⟩

/-- A derived line can be used any number of times, and is paid for once. -/
theorem cut (hp : DerivableAtCost R weight given p a) (hl : DerivableAtCost R weight (p :: given) l b) :
    DerivableAtCost R weight given l (a + b) := by
  intro old hd hs
  obtain ⟨mid, hmid, hsub, hmem, hw⟩ := hp old hd hs
  obtain ⟨new, hnew, hsub', hmem', hw'⟩ := hl mid hmid (List.cons_subset.2 ⟨hmem, List.Subset.trans hs hsub⟩)
  exact ⟨new, hnew, List.Subset.trans hsub hsub', hmem', by omega⟩

theorem weaken {more : List Line} (h : DerivableAtCost R weight given l a) (hs : given ⊆ more) :
    DerivableAtCost R weight more l a :=
  fun old hd hmore => h old hd (List.Subset.trans hs hmore)

theorem infer₀ (hr : R [] l) : DerivableAtCost R weight given l (weight l) := infer hr (by simp)

theorem infer₁ (hr : R [p] l) (hp : DerivableAtCost R weight given p a) : DerivableAtCost R weight given l (a + weight l) :=
  hp.cut (infer hr (by simp))

theorem infer₂ (hr : R [p, q] l) (hp : DerivableAtCost R weight given p a) (hq : DerivableAtCost R weight given q b) :
    DerivableAtCost R weight given l (a + (b + weight l)) :=
  hp.cut ((hq.weaken (by simp)).cut (infer hr (by simp)))

end DerivableAtCost

/-- If each inference of one system can be imitated in another at cost `c`, then a derivation can be imitated at `c` times
its length. -/
theorem Derivation.simulate_cost {S : List Line' → Line' → Prop} {lines : List Line'} (h : Derivation S lines)
    (f : Line' → Line) {c : Nat} (step : ∀ ps l, S ps l → DerivableAtCost R weight (ps.map f) (f l) c) :
    ∃ new, Derivation R new ∧ lines.map f ⊆ new ∧ (new.map weight).sum ≤ c * lines.length := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | cons _ hr hs ih =>
    obtain ⟨old, hold, hmem, hw⟩ := ih
    obtain ⟨new, hnew, hsub, hl, hw'⟩ := step _ _ hr old hold (List.Subset.trans (List.map_subset f hs) hmem)
    refine ⟨new, hnew, List.cons_subset.2 ⟨hl, List.Subset.trans hmem hsub⟩, ?_⟩
    rw [List.length_cons, Nat.mul_succ]; omega

theorem sum_map_one (lines : List Line) : (lines.map fun _ => 1).sum = lines.length := by
  induction lines with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.add_comm]

end ProofSystems
end

-- DepthHierarchy.UpperBound.Derivations
section
/-!
# Two facts about derivations in any proof system
-/
namespace DepthHierarchy.Upper
open ProofSystems
variable {L : Type} {R : List L → L → Prop} {weight : L → ℕ} {given ps lines : List L} {l : L} {a b : ℕ}

/-- Derive all the lines `ps`, and then use them. -/
theorem derive_all (each : ∀ p ∈ ps, DerivableAtCost R weight given p a) (rest : DerivableAtCost R weight (ps ++ given) l b) :
    DerivableAtCost R weight given l (ps.length * a + b) := by
  induction ps generalizing b with
  | nil => simpa using rest
  | cons p ps ih =>
    rw [List.forall_mem_cons] at each
    exact (ih each.2 ((each.1.weaken (by simp)).cut rest)).mono (by rw [List.length_cons, Nat.succ_mul]; omega)

/-- A derivation uses only the inferences among its own lines. -/
theorem derivation_within (h : Derivation R lines) {all : List L} (sub : lines ⊆ all) :
    Derivation (fun ps l => R ps l ∧ l ∈ all ∧ ps ⊆ all) lines := by
  induction h with
  | nil => exact .nil
  | cons _ rule earlier ih =>
    rw [List.cons_subset] at sub
    exact (ih sub.2).cons ⟨rule, sub.1, List.Subset.trans earlier sub.2⟩ earlier

end DepthHierarchy.Upper
end

-- DepthHierarchy.UpperBound.Expansion
section
/-!
# From an outline to a refutation in LK

A lemma `Δ` that was proved on the way to `Γ` becomes the line `Δ, Γ`. An outline of cost `n` then gives at most `4 n` lines of at
most `n + 2` formulas each. Renaming the variables afterwards changes neither size nor depth.
-/
namespace DepthHierarchy.Upper
open ProofSystems LK

section Expansion
variable {τ : ThreeCNF} {S : System τ.Var} {H : Set (Line τ.Var)} {given : List (Line τ.Var)} {Γ Δ : Line τ.Var} {n w : ℕ}

/-- An inference of LK whose conclusion consists of at most `w` allowed formulas. -/
def Step (S : System τ.Var) (w : ℕ) (ps : List (Line τ.Var)) (Γ : Line τ.Var) : Prop :=
  Infers τ.toCNF ps Γ ∧ (∀ φ ∈ Γ, S.Allowed φ) ∧ Γ.length ≤ w

/-- Each lemma `Δ` of `H` has been derived in the form `Δ, Γ`. -/
def Available (S : System τ.Var) (H : Set (Line τ.Var)) (Γ : Line τ.Var) (given : List (Line τ.Var)) : Prop :=
  ∀ Δ ∈ H, (∀ φ ∈ Δ, S.Allowed φ) ∧ ∃ L ∈ given, L ⊆ Δ ++ Γ

/-- Weaken lemmas to the premises of a rule, apply it, and weaken its conclusion. -/
theorem apply_rule {ps} (rule : Infers τ.toCNF ps Δ) (sub : Δ ⊆ Γ) (premises : ∀ p ∈ ps, ∃ θ, [θ] ∈ H ∧ θ :: Γ = p)
    (available : Available S H Γ given) (allowed : ∀ φ ∈ Γ, S.Allowed φ)
    (bounds : Δ.length ≤ w ∧ Γ.length < w ∧ ps.length + 2 ≤ n) : DerivableAtCost (Step S w) (fun _ => 1) given Γ n := by
  refine (derive_all (ps := ps) (a := 1) (b := 2) (fun p hp => ?_) ?_).mono (by omega)
  · obtain ⟨θ, hθ, rfl⟩ := premises p hp
    obtain ⟨ok, L, hL, weaker⟩ := available _ hθ
    exact .infer (ps := [L]) ⟨.weaken weaker, List.forall_mem_cons.2 ⟨ok θ (.head _), allowed⟩, bounds.2.1⟩ (by simpa using hL)
  · exact .infer₁ (p := Δ) (a := 1) ⟨.weaken sub, allowed, bounds.2.1.le⟩
      (.infer (ps := ps) ⟨rule, fun φ hφ => allowed φ (sub hφ), bounds.1⟩ (by simp))

theorem Proves.derivable (clauses : S.clauses = Set.range τ.lit) (h : Proves S H Γ n) (available : Available S H Γ given)
    (allowed : ∀ φ ∈ Γ, S.Allowed φ) (room : Γ.length + n + 2 ≤ w) :
    DerivableAtCost (Step S w) (fun _ => 1) given Γ (4 * n) := by
  induction h generalizing given with
  | @share H Γ a b n Δ ok _ _ cost ih₁ ih₂ =>
    refine ((ih₁ (fun E hE => ?_) (List.forall_mem_append.2 ⟨ok, allowed⟩) (by simp; omega)).cut
      (ih₂ (fun E hE => ?_) allowed (by omega))).mono (by omega)
    · obtain ⟨okE, L, hL, sub⟩ := available E hE
      exact ⟨okE, L, hL, fun φ hφ => by have := sub hφ; simp only [List.mem_append] at this ⊢; tauto⟩
    · obtain rfl | hE := Set.mem_insert_iff.1 hE
      · exact ⟨ok, _, .head _, fun _ => id⟩
      · obtain ⟨okE, L, hL, sub⟩ := available E hE
        exact ⟨okE, L, .tail _ hL, sub⟩
  | @earlier H Γ Δ n h sub pos =>
    obtain ⟨-, L, hL, weaker⟩ := available _ h
    have step : Step S w [L] Γ := ⟨.weaken (List.Subset.trans weaker (by simpa using sub)), allowed, by omega⟩
    exact (DerivableAtCost.infer step (by simpa using hL)).mono (by omega)
  | clause h sub pos =>
    obtain ⟨c, rfl⟩ := clauses ▸ h
    exact apply_rule (.clause (τ.clause_mem c)) (by simp [ThreeCNF.clause, sub]) (by simp) available allowed
      (by simp [ThreeCNF.clause]; omega)
  | excludedMiddle y sub pos => exact apply_rule (.excludedMiddle y) (by simp [sub]) (by simp) available allowed (by simp; omega)
  | cut φ h₁ h₂ pos => exact apply_rule (.cut φ _) (fun _ => id) (by simp [h₁, h₂]) available allowed (by simp; omega)
  | @or H Γ n θ Θ h hθ premise pos =>
    exact apply_rule (.or Γ hθ) (by simp [h]) (by simp [premise]) available allowed (by simp; omega)
  | @and H Γ n Θ h premises cost =>
    exact apply_rule (.and Θ Γ) (by simp [h]) (List.forall_mem_map.2 fun θ hθ => ⟨θ, premises θ hθ, rfl⟩) available allowed
      (by simp; omega)

/-- An outline gives a refutation of polynomial size. -/
theorem HasOutline.refutation {A} (h : HasOutline τ A n) : ∃ lines, Refutation A τ.toCNF lines ∧ size lines ≤ 16 * n ^ 3 := by
  obtain ⟨S, clauses, allowed, proof⟩ := h
  obtain ⟨lines, derivation, -, empty, count⟩ :=
    proof.derivable (given := []) (w := n + 2) clauses (by simp [Available]) (by simp) (by simp) [] .nil (by simp)
  have good := derivation.forall_mem (P := fun Γ => (∀ φ ∈ Γ, S.Allowed φ) ∧ Γ.length ≤ n + 2) fun _ _ step _ => step.2
  have small : ∀ Γ ∈ lines, Line.size Γ ≤ 4 * n ^ 2 := fun Γ hΓ => by
    have := (Complexity.sum_map_le_length_mul fun φ hφ => (allowed φ ((good Γ hΓ).1 φ hφ)).2).trans
      (Nat.mul_le_mul_right n (good Γ hΓ).2)
    have := proof.pos
    rw [Line.size]; nlinarith
  refine ⟨lines, ⟨derivation.mono fun _ _ step => step.1, empty, fun Γ hΓ φ hφ => (allowed φ ((good Γ hΓ).1 φ hφ)).1⟩, ?_⟩
  rw [sum_map_one, sum_map_one, List.length_nil, Nat.zero_add] at count
  calc size lines ≤ lines.length * (4 * n ^ 2) := Complexity.sum_map_le_length_mul small
    _ ≤ 4 * n * (4 * n ^ 2) := by gcongr
    _ = 16 * n ^ 3 := by ring

end Expansion

/-! ## Renaming the variables -/

variable {V W : Type} (f : V → W)

def rename : Formula V → Formula W
  | .lit l => .lit (f l.1, l.2)
  | .or Θ => .or (Θ.map rename)
  | .and Θ => .and (Θ.map rename)

theorem rename_neg (φ : Formula V) : rename f φ.neg = (rename f φ).neg := by
  induction φ using Formula.induction with
  | lit l => simp [rename]
  | or Θ ih | and Θ ih => simpa [rename] using ih

theorem size_rename (φ : Formula V) : (rename f φ).size = φ.size := by
  induction φ using Formula.induction with
  | lit l => simp [rename]
  | or Θ ih | and Θ ih => simp [rename, List.map_congr_left (f := Formula.size ∘ rename f) (g := Formula.size) ih]

theorem rename_lits (ls : List (Literal V)) :
    (ls.map Formula.lit).map (rename f) = (ls.map fun l => (f l.1, l.2)).map .lit := by
  simp [rename]

theorem depthFanIn_rename {d k} {φ : Formula V} (h : DepthFanIn d k φ) : DepthFanIn d k (rename f φ) := by
  induction h with
  | lit l => rw [rename]; exact .lit _
  | bottomOr h => rw [rename, rename_lits]; exact .bottomOr (by simpa using h)
  | bottomAnd h => rw [rename, rename_lits]; exact .bottomAnd (by simpa using h)
  | or _ ih => rw [rename]; exact .or (List.forall_mem_map.2 ih)
  | and _ ih => rw [rename]; exact .and (List.forall_mem_map.2 ih)

theorem infers_rename {τ : CNF V} {Φ : CNF W} (clauses : ∀ C ∈ τ, (C.map fun l => (f l.1, l.2)) ∈ Φ) {ps Γ}
    (h : Infers τ ps Γ) : Infers Φ (ps.map (List.map (rename f))) (Γ.map (rename f)) := by
  cases h with
  | clause h => rw [rename_lits]; exact .clause (clauses _ h)
  | excludedMiddle y => simpa [rename] using Infers.excludedMiddle (f y)
  | weaken h => exact .weaken (List.map_subset _ h)
  | cut φ => simpa [rename_neg] using Infers.cut (rename f φ) _
  | or Γ h => simpa [rename] using Infers.or _ (List.mem_map_of_mem h)
  | and Θ Γ => simpa [rename, Function.comp_def] using Infers.and (τ := Φ) (Θ.map (rename f)) (Γ.map (rename f))

theorem refutation_rename {τ : ThreeCNF} {name : τ.Var → W} {Φ d k lines} (renamed : τ.Renamed name Φ)
    (h : Refutation (DepthFanIn d k) τ.toCNF lines) :
    ∃ lines', Refutation (DepthFanIn d k) Φ lines' ∧ size lines' = size lines := by
  refine ⟨lines.map (List.map (rename name)), ⟨?_, List.mem_map.2 ⟨[], h.empty, rfl⟩, ?_⟩, ?_⟩
  · refine h.derivation.map _ fun ps Γ rule => ⟨_, infers_rename name (fun C hC => ?_) rule, fun _ => id⟩
    obtain ⟨c, rfl⟩ := ThreeCNF.mem_toCNF.1 hC
    exact (renamed.mem_iff _).2 ⟨c, rfl⟩
  · exact List.forall_mem_map.2 fun Γ hΓ => List.forall_mem_map.2 fun φ hφ => depthFanIn_rename name (h.allowed Γ hΓ φ hφ)
  · have same : ∀ Γ : Line τ.Var, Line.size (Γ.map (rename name)) = Line.size Γ := by
      simp [Line.size, Function.comp_def, size_rename]
    simp only [size, List.map_map, Function.comp_def, same]

end DepthHierarchy.Upper
end

-- DepthHierarchy.UpperBound
section
/-!
# Reading the hidden values: the upper bound (Section 13)

Resolution refutes the ordering principle. Each lift adds one level to the refutation, of fan-in `q + 1`, and multiplies its cost by a
polynomial in the number of rows. We work with outlines of refutations throughout, and expand to LK once, at the end.

The exponents are not optimized. With `R ≤ n^36` rows, the ordering principle costs `R^16` and each lift a factor `R^62`, which makes
at most `n^(2808 (d+1))`. Expanding the outline cubes this.
-/
namespace DepthHierarchy
open ProofSystems LK

namespace Upper
open Lift
variable {τ : ThreeCNF} {q M R d n : ℕ}

/-- `LK_{d,k}` on the clauses of `τ`, with formulas of size at most `s`. -/
def bounded (τ : ThreeCNF) (d k : ℕ) {s : ℕ} (hs : 0 < s) (b : ℕ) : System τ.Var where
  clauses := Set.range τ.lit
  Allowed φ := DepthFanIn d k φ ∧ φ.size ≤ s
  allowed_lit l := ⟨.lit l, (Formula.size_lit l).trans_le hs⟩
  allowed_neg h := ⟨h.1.neg, (Formula.size_neg _).trans_le h.2⟩
  breadth := b + 2
  two_le := by omega

theorem System.budget_le {V : Type} (S : System V) {e c : ℕ} (hR : S.breadth + 1 ≤ R) (hc : 2 * e = c) : S.budget e ≤ R ^ c := by
  rw [budget, ← pow_mul, hc]; exact Nat.pow_le_pow_left hR c

/-- **Lemma 13.2.** A refutation of `τ` becomes one of its lift, with a new bottom level of fan-in `q + 1`. -/
theorem HasOutline.lift (hq : 0 < q) (hM : 0 < M) (hR : rows q M + 3 ≤ R) (h : HasOutline τ (Depth d) n) :
    HasOutline (lift q M τ) (DepthFanIn d (q + 1)) (n * R ^ 62) := by
  obtain ⟨S, clauses, allowed, proof⟩ := h
  have many : 2 * q < rows q M := by unfold rows; nlinarith
  have room : rows q M * (q + 2) ≤ R ^ 62 :=
    calc _ ≤ R ^ 2 := by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have pos : 0 < R ^ 62 := Nat.pow_pos (by omega)
  let S' := bounded (DepthHierarchy.lift q M τ) d (q + 1) (Nat.mul_pos proof.pos pos) (rows q M)
  have wide : WideTerms S' := by
    refine ⟨fun c => ⟨c, rfl⟩, fun t ht => ⟨.bottomAnd ht, ?_⟩, hq, many, Nat.lt_add_of_pos_right (by omega)⟩
    calc (term t).size ≤ q + 2 := by rw [size_term]; omega
      _ ≤ rows q M * (q + 2) := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ _ := room.trans (Nat.le_mul_of_pos_left _ proof.pos)
  have small : ∀ ℓ : Literal τ.Var, ((hidden q (rows q M) ℓ).map Formula.size).sum ≤ R ^ 62 := fun ℓ =>
    (Complexity.sum_map_le_length_mul (n := q + 2) (List.forall_mem_map.2 fun r _ => by simp [size_term])).trans
      (by rwa [List.length_map, List.length_finRange])
  have reads : Reads S S' (hidden q (rows q M)) 27 :=
    { length := fun ℓ => (wide.fits (by simp)).length
      allowed := fun φ hφ b ψ hψ =>
        ⟨depth_subst (fun ℓ => List.forall_mem_map.2 fun r _ => .bottomAnd (by simp)) (allowed φ hφ).1 b ψ hψ,
          (List.le_sum_of_mem (List.mem_map_of_mem hψ)).trans ((size_subst pos small b φ).trans
            (Nat.mul_comm n _ ▸ Nat.mul_le_mul_left _ (allowed φ hφ).2))⟩
      has_value := fun y goal => wide.has_value (e := 12) y goal
      satisfies := fun C hC goal => by obtain ⟨c, rfl⟩ := clauses ▸ hC; exact wide.satisfies (e := 0) c goal
      one_value := fun ℓ _ ht _ ht' => wide.one_value (e := 9) ℓ ht ht' }
  exact ⟨S', rfl, fun _ => id, (reads.translate proof (by simp)).mono
    (Nat.mul_le_mul_left _ (S'.budget_le hR (by omega)))⟩

/-- One level for each lift. -/
theorem HasOutline.liftTimes (hq : 0 < q) (hM : 0 < M) (hR : rows q M + 3 ≤ R) (h : HasOutline τ (Depth 0) n) (d : ℕ) :
    HasOutline (liftTimes q M τ d) (Depth d) (n * (R ^ 62) ^ d) := by
  induction d with
  | zero => exact h.mono (fun _ => id) (by simp)
  | succ d ih => exact (ih.lift hq hM hR).mono (fun _ => DepthFanIn.depth) (by rw [pow_succ _ d, Nat.mul_assoc])

/-- The tables of `τ_{d,k,n}` have `n^O(1)` rows. -/
theorem rows_le {D : ℕ} (hn : 2 ≤ n) (hq : q ≤ n ^ 9) (hD : D ≤ n ^ 9) : rows q (2 ^ 14 * D) + 3 ≤ n ^ 36 := by
  have := Nat.mul_le_mul hD hq
  have : 0 < n ^ 9 * n ^ 9 := by positivity
  calc rows q (2 ^ 14 * D) + 3 = 163840 * (D * q) + 4 := by unfold rows; ring
    _ ≤ 2 ^ 18 * (n ^ 9 * n ^ 9) := by omega
    _ ≤ n ^ 18 * (n ^ 9 * n ^ 9) := by gcongr
    _ = n ^ 36 := by ring

theorem separating_outline {k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    HasOutline (separating d k n) (DepthFanIn d (k + 1)) (n ^ (2808 * (d + 1))) := by
  have pos : 0 < k * (8 * n) * (8 * n) := by positivity
  have hm : k * (8 * n) * (8 * n) ≤ n ^ 9 :=
    calc k * (8 * n) * (8 * n) = k * (2 ^ 3 * n) * (2 ^ 3 * n) := rfl
      _ ≤ n * (n ^ 3 * n) * (n ^ 3 * n) := by gcongr
      _ = n ^ 9 := by ring
  have hD : k * (8 * n) ≤ n ^ 9 := (Nat.le_mul_of_pos_right _ (by omega)).trans hm
  have hk' : k ≤ n ^ 9 := (Nat.le_mul_of_pos_right _ (by omega)).trans hD
  have points : k * (8 * n) * (8 * n) + 3 ≤ n ^ 36 := le_trans (by unfold rows; omega) (rows_le hn hm (hk.trans hk'))
  have base := (ordering_outline pos).mono (fun _ => id) (Nat.pow_le_pow_left points 16)
  have inner := HasOutline.liftTimes pos (by positivity) (rows_le hn hm hD) base d
  have outer := HasOutline.lift hk (by positivity) (rows_le hn hk' hk') inner
  refine HasOutline.mono outer (fun _ => id) ?_
  simp only [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

end Upper

/-- **Proposition 13.3**, for any numbering of the variables. -/
theorem upper_bound : ∃ c : ℕ, ∀ d k n : ℕ, 2 ≤ n → 1 ≤ k → k ≤ n → ∀ name (Φ : CNF ℕ), (separating d k n).Renamed name Φ →
    ∃ lines, LK.Refutation (DepthFanIn d (k + 1)) Φ lines ∧ LK.size lines ≤ n ^ (c * (d + 1)) := by
  refine ⟨8428, fun d k n hn hk hkn name Φ renamed => ?_⟩
  obtain ⟨named, refutation, small⟩ := (Upper.separating_outline (d := d) hn hk hkn).refutation
  obtain ⟨lines, refutation, same⟩ := Upper.refutation_rename renamed refutation
  refine ⟨lines, refutation, ?_⟩
  calc LK.size lines ≤ 2 ^ 4 * (n ^ (2808 * (d + 1))) ^ 3 := same.trans_le small
    _ ≤ n ^ 4 * (n ^ (2808 * (d + 1))) ^ 3 := by gcongr
    _ ≤ n ^ (8428 * (d + 1)) := by rw [← pow_mul, ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

end DepthHierarchy
end

-- DepthHierarchy.Adversary.Ordering
section
/-!
# The adversary for the ordering principle (Lemma 11.3(b))

The adversary gives each point a height, and names for some points `b` a lower point `below b`. Asked for a point below one that
has none yet, it takes a point that is not under discussion and moves it down.
-/
namespace DepthHierarchy.OP
open ProofSystems
variable {m : ℕ}

/-- The answers that the adversary gives. The variable `aux b j` says that `below b` is among the first `j` points. -/
def Answer (height : Fin m → ℤ) (below : Fin m → Fin m) : Literal (Var m) → Prop
  | (.precedes a b, v) => v = true ↔ height a < height b
  | (.aux b j, v) => height (below b) < height b ∧ (v = true ↔ (below b).val < j.val)

/-- The two points on which the answer about a variable depends. -/
def points (below : Fin m → Fin m) : Var m → List (Fin m)
  | .precedes a b => [a, b]
  | .aux b _ => [b, below b]

/-- The family `𝓗_m`. -/
def Defended (π : PartialAssignment (Var m)) : Prop := ∃ height below, ∀ l ∈ π, Answer height below l

theorem exists_undiscussed (below : Fin m → Fin m) (b : Fin m) {π : PartialAssignment (Var m)} (short : π.length < m / 2) :
    ∃ p, p ≠ b ∧ ∀ l ∈ π, p ∉ points below l.1 := by
  let discussed := b :: π.flatMap fun l => points below l.1
  have two (v) : (points below v).length = 2 := by cases v <;> rfl
  obtain ⟨p, -, fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := .univ) <|
    discussed.toFinset_card_le.trans_lt (by simp [discussed, two]; omega)
  rw [List.mem_toFinset, List.mem_cons, List.mem_flatMap] at fresh
  exact ⟨p, fun e => fresh (.inl e), fun l hl hp => fresh (.inr ⟨l, hl, hp⟩)⟩

theorem Defended.extend {π : PartialAssignment (Var m)} (h : Defended π) (short : π.length < m / 2) (v : Var m) :
    ∃ c, Defended ((v, c) :: π) := by
  obtain ⟨height, below, h⟩ := h
  rcases v with ⟨a, b⟩ | ⟨b, j⟩
  · exact ⟨decide (height a < height b), height, below, List.forall_mem_cons.2 ⟨by simp [Answer], h⟩⟩
  by_cases named : height (below b) < height b
  · exact ⟨decide ((below b).val < j.val), height, below, List.forall_mem_cons.2 ⟨by simp [Answer, named], h⟩⟩
  obtain ⟨p, ne, fresh⟩ := exists_undiscussed below b short
  refine ⟨decide (p.val < j.val), Function.update height p (height b - 1), Function.update below b p,
    List.forall_mem_cons.2 ⟨by simp [Answer, ne.symm], fun l hl => ?_⟩⟩
  have old := h l hl
  have fresh := fresh l hl
  rcases l with ⟨⟨a, a'⟩ | ⟨a, i⟩, c⟩ <;> simp only [points, List.mem_cons, List.not_mem_nil, or_false, not_or] at fresh
  · simpa [Answer, Ne.symm fresh.1, Ne.symm fresh.2] using old
  · have : a ≠ b := fun e => named (e ▸ old.1)
    simpa [Answer, this, Ne.symm fresh.1, Ne.symm fresh.2] using old

theorem Defended.safe {π : PartialAssignment (Var m)} (h : Defended π) (c : Clause m) : ¬π.Falsifies ((OP m).clause c) := by
  obtain ⟨height, below, h⟩ := h
  intro falsified
  have wrong : ∀ j, Answer height below (negate (lit m c j)) := fun j =>
    h _ (falsified _ ((ThreeCNF.mem_clause (τ := OP m)).2 ⟨j, rfl⟩))
  have h₀ := wrong 0
  have h₁ := wrong 1
  have h₂ := wrong 2
  rcases c with a | ⟨a, b, c⟩ | ⟨b, _ | j | _⟩ <;> simp [lit, split, Answer] at h₀ h₁ h₂
  · omega
  · obtain rfl : below b = j := by omega
    omega

/-- **Lemma 11.3(b).** -/
theorem consistent (m : ℕ) : (OP m).toCNF.Consistent (m / 2) := by
  refine ⟨Defended, ⟨fun _ => 0, id, by simp⟩, ?_, ?_, fun π h short => h.extend short, fun π h C hC => ?_⟩
  · rintro π ⟨height, below, h⟩ v ⟨yes, no⟩
    have yes := h _ yes
    have no := h _ no
    cases v <;> simp [Answer] at yes no <;> omega
  · rintro π π' ⟨height, below, h⟩ sub
    exact ⟨height, below, fun l hl => h l (sub hl)⟩
  · obtain ⟨c, rfl⟩ := ThreeCNF.mem_toCNF.1 hC
    exact h.safe c

end DepthHierarchy.OP
end

-- DepthHierarchy.Switching.CanonicalTree
section
/-!
# The canonical decision tree of a projected DNF (Definition 14.3)

The tree finds the first term that can still be made true without falsifying a clause of `τ`, and asks about one of its open
variables. It is described here by its paths. If it has no long path, then a shallow tree locally represents the DNF.
-/
namespace DepthHierarchy.Switching
open ProofSystems Complexity Classical
variable {V W : Type}

/-- Some term of `F` is true under the partial assignment `π`. -/
def Satisfies (π : Set (Literal W)) (F : DNF W) : Prop := ∃ t ∈ F, ∀ l ∈ t, l ∈ π

/-- Some decision tree of height at most `h` locally decides `P`. -/
def Shallow (τ : CNF V) (h : ℕ) (P : Set (Literal V) → Prop) : Prop := ∃ T, T.depth ≤ h ∧ LocallyDecides τ T P

section
variable (τ : CNF V) (ρ : Projection W V) (F : DNF W)

/-- Some locally consistent extension of `π` satisfies `t^ρ`. -/
def Compatible (π : Set (Literal V)) (t : List (Literal W)) : Prop :=
  ∃ π', π ⊆ π' ∧ LocallyConsistent τ π' ∧ ∀ l ∈ t, (ρ l.1).Is π' l.2

noncomputable def firstTerm (π : Set (Literal V)) : Option (List (Literal W)) := F.find? (Compatible τ ρ π ·)

/-- The variable `y` occurs in `t^ρ`. -/
def Reads (t : List (Literal W)) (y : V) : Prop := ∃ l ∈ t, ∃ s, ρ l.1 = .lit (y, s)

/-- The variables of `t^ρ` that `π` does not set. -/
def unset (π : Set (Literal V)) (t : List (Literal W)) : Set V := {y | Reads ρ t y ∧ ∀ b, (y, b) ∉ π}

noncomputable def nextQuery (π : Set (Literal V)) (t : List (Literal W)) : Option V :=
  if h : ∃ y, y ∈ unset ρ π t then some h.choose else none

/-- From the node `π`, the canonical tree of `F^ρ` has a path whose queries are caused by the listed terms. -/
inductive Path : Set (Literal V) → List (List (Literal W)) → Prop
  | nil {π} : Path π []
  | cons {π t y ts} (b : Bool) : firstTerm τ ρ F π = some t → nextQuery ρ π t = some y → Path (insert (y, b) π) ts →
      Path π (t :: ts)

/-- The canonical tree of `F^ρ` has height at least `h`. -/
def Deep (h : ℕ) : Prop := ∃ ts, ts.length = h ∧ Path τ ρ F ∅ ts

end

variable {τ : CNF V} {ρ ρ' : Projection W V} {F : DNF W} {π : Set (Literal V)} {t t' : List (Literal W)} {y : V}
  {ts : List (List (Literal W))} {h h' : ℕ} {P Q : Set (Literal V) → Prop}

/-! ## One step of the tree -/

theorem firstTerm_mem (h : firstTerm τ ρ F π = some t) : t ∈ F := List.mem_of_find?_eq_some h

theorem firstTerm_compatible (h : firstTerm τ ρ F π = some t) : Compatible τ ρ π t := by
  simpa using List.find?_some h

theorem firstTerm_eq_none : firstTerm τ ρ F π = none ↔ ∀ t ∈ F, ¬Compatible τ ρ π t := by simp [firstTerm]

/-- If each of two first terms is also compatible under the other projection, then neither comes before the other. -/
theorem firstTerm_unique (h : firstTerm τ ρ F π = some t) (h' : firstTerm τ ρ' F π = some t') (ht : Compatible τ ρ' π t)
    (ht' : Compatible τ ρ π t') : t' = t := by
  unfold firstTerm at h h'
  induction F with grind

theorem nextQuery_unset (h : nextQuery ρ π t = some y) : Reads ρ t y ∧ ∀ b, (y, b) ∉ π := by
  unfold nextQuery at h
  split at h
  next some => cases h; exact some.choose_spec
  next => cases h

theorem compatible_congr (h : ∀ l ∈ t, ρ l.1 = ρ' l.1) : Compatible τ ρ π t ↔ Compatible τ ρ' π t :=
  exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun l hl => by rw [h l hl]

theorem nextQuery_congr (h : ∀ l ∈ t, ρ l.1 = ρ' l.1) : nextQuery ρ π t = nextQuery ρ' π t := by
  have : unset ρ π t = unset ρ' π t :=
    Set.ext fun y => and_congr_left fun _ => exists_congr fun l => and_congr_right fun hl => by rw [h l hl]
  simp only [nextQuery, this]

theorem firstTerm_congr (h : ∀ t ∈ F, ∀ l ∈ t, ρ l.1 = ρ' l.1) : firstTerm τ ρ F π = firstTerm τ ρ' F π :=
  List.find?_congr fun t ht => decide_eq_decide.2 (compatible_congr (h t ht))

/-- A compatible term with no variable left to ask about is true. -/
theorem Compatible.satisfied (h : Compatible τ ρ π t) (done : nextQuery ρ π t = none) : ∀ l ∈ t, l ∈ ρ.pull π := by
  obtain ⟨π', sub, consistent, holds⟩ := h
  intro l hl
  have holds := holds l hl
  rw [Projection.mem_pull]
  rcases image : ρ l.1 with c | ⟨y, s⟩ <;> rw [image] at holds
  · exact holds
  · obtain ⟨b, hb⟩ : ∃ b, (y, b) ∈ π := by
      by_contra free
      rw [nextQuery, dif_pos ⟨y, ⟨l, hl, s, image⟩, fun b hb => free ⟨b, hb⟩⟩] at done
      cases done
    cases consistent.unique (sub hb) holds
    exact hb

/-! ## Paths -/

theorem Path.causes (p : Path τ ρ F π ts) : ∀ t ∈ ts, t ∈ F ∧ ∃ y, Reads ρ t y := by
  induction p with
  | nil => simp
  | cons b first query _ ih => exact List.forall_mem_cons.2 ⟨⟨firstTerm_mem first, _, (nextQuery_unset query).1⟩, ih⟩

/-- A path survives the removal of terms that cause none of its queries. -/
theorem Path.filter (p : Path τ ρ F π ts) {keep : List (Literal W) → Bool} (h : ∀ t ∈ ts, keep t) :
    Path τ ρ (F.filter keep) π ts := by
  induction p with
  | nil => exact .nil
  | cons b first query _ ih =>
    refine .cons b ?_ query (ih fun t ht => h t (.tail _ ht))
    obtain ⟨compatible, before, after, split, none⟩ := List.find?_eq_some_iff_append.1 first
    exact List.find?_eq_some_iff_append.2 ⟨compatible, before.filter keep, after.filter keep,
      by simp [split, h _ (.head _)], fun s hs => none s (List.mem_filter.1 hs).1⟩

/-- No variable is queried twice. -/
theorem Path.queries (p : Path τ ρ F π ts) :
    ∃ Y : Finset V, Y.card = ts.length ∧ ∀ y ∈ Y, Reads ρ ts.flatten y ∧ ∀ b, (y, b) ∉ π := by
  induction p with
  | nil => exact ⟨∅, by simp⟩
  | @cons π t y ts b _ query _ ih =>
    obtain ⟨Y, card, later⟩ := ih
    obtain ⟨⟨l, hl, image⟩, free⟩ := nextQuery_unset query
    have new : y ∉ Y := fun hy => (later y hy).2 b (Or.inl rfl)
    refine ⟨insert y Y, by simp [new, card], fun z hz => ?_⟩
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact ⟨⟨l, List.mem_append_left _ hl, image⟩, free⟩
    · obtain ⟨⟨l, hl, image⟩, free⟩ := later z hz
      exact ⟨⟨l, List.mem_append_right _ hl, image⟩, fun c hc => free c (Or.inr hc)⟩

/-- The canonical tree locally represents `F^ρ`. -/
theorem shallow_of_not_deep (short : ¬Deep τ ρ F h) : Shallow τ h fun π => Satisfies (ρ.pull π) F := by
  suffices ∀ π₀, (¬∃ ts, ts.length = h ∧ Path τ ρ F π₀ ts) → ∃ T : DecisionTree V Bool, T.depth ≤ h ∧
      ∀ π, π₀ ⊆ π → LocallyConsistent τ π → ∀ b, Reaches T π b → (b = true ↔ Satisfies (ρ.pull π) F) from
    (this ∅ short).imp fun T hT => ⟨hT.1, fun π => hT.2 π (Set.empty_subset _)⟩
  clear short
  induction h with
  | zero => exact fun π₀ short => absurd ⟨[], rfl, .nil⟩ short
  | succ h ih =>
    intro π₀ short
    rcases first : firstTerm τ ρ F π₀ with _ | t
    · refine ⟨.leaf false, Nat.zero_le _, ?_⟩
      rintro π sub consistent b ⟨⟩
      exact iff_of_false (by simp) fun ⟨t, ht, holds⟩ => firstTerm_eq_none.1 first t ht ⟨π, sub, consistent, holds⟩
    rcases query : nextQuery ρ π₀ t with _ | y
    · refine ⟨.leaf true, Nat.zero_le _, ?_⟩
      rintro π sub - b ⟨⟩
      exact iff_of_true rfl
        ⟨t, firstTerm_mem first, fun l hl => ρ.pull_mono sub ((firstTerm_compatible first).satisfied query l hl)⟩
    choose next low correct using fun b =>
      ih (insert (y, b) π₀) fun ⟨ts, length, p⟩ => short ⟨t :: ts, by simp [length], .cons b first query p⟩
    refine ⟨.query y next, Nat.succ_le_succ (max_le (low _) (low _)), ?_⟩
    rintro π sub consistent b ⟨c, hc, reaches⟩
    exact correct c π (Set.insert_subset hc sub) consistent b reaches

/-! ## Running trees one after another -/

theorem Shallow.const (p : Prop) : Shallow τ h fun _ => p :=
  ⟨.leaf p, Nat.zero_le _, by rintro π - b ⟨⟩; simp⟩

theorem Shallow.congr (hP : Shallow τ h P) (same : ∀ π, P π ↔ Q π) : Shallow τ h Q :=
  (funext fun π => propext (same π) : P = Q) ▸ hP

theorem Shallow.or (hP : Shallow τ h P) (hQ : Shallow τ h' Q) : Shallow τ (h + h') fun π => P π ∨ Q π := by
  obtain ⟨A, lowA, hA⟩ := hP
  obtain ⟨B, lowB, hB⟩ := hQ
  have both (A : DecisionTree V Bool) : ∃ T : DecisionTree V Bool, T.depth ≤ A.depth + B.depth ∧
      ∀ π b, Reaches T π b → Reaches A π true ∧ true = b ∨ Reaches A π false ∧ Reaches B π b := by
    induction A with
    | leaf a =>
      cases a
      · exact ⟨B, Nat.le_add_left _ _, fun _ _ h => .inr ⟨rfl, h⟩⟩
      · exact ⟨.leaf true, Nat.zero_le _, fun _ _ h => .inl ⟨rfl, h⟩⟩
    | query y next ih =>
      choose T low correct using ih
      refine ⟨.query y T, ?_, fun π b ⟨c, hc, h⟩ =>
        (correct c π b h).imp (.imp_left fun h => ⟨c, hc, h⟩) (.imp_left fun h => ⟨c, hc, h⟩)⟩
      have := low false
      have := low true
      simp only [DecisionTree.depth]; omega
  obtain ⟨T, low, correct⟩ := both A
  refine ⟨T, by omega, fun π hπ b reaches => ?_⟩
  rcases correct π b reaches with ⟨a, rfl⟩ | ⟨a, hb⟩
  · simp [← hA π hπ _ a]
  · simp [← hA π hπ _ a, ← hB π hπ _ hb]

theorem Shallow.any {k : ℕ} {P : Fin k → Set (Literal V) → Prop} (hP : ∀ i, Shallow τ h (P i)) :
    Shallow τ (k * h) fun π => ∃ i, P i π := by
  induction k with
  | zero => exact (Shallow.const False).congr (by simp)
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * h)]
    exact ((hP 0).or (ih fun i => hP i.succ)).congr fun π => (Fin.exists_fin_succ (P := (P · π))).symm

end DepthHierarchy.Switching
end

-- DepthHierarchy.Switching.Decoding
section
/-!
# A long path gives away many uncolored rows (Lemma 14.4, Steps 3 and 4)

Fill the uncolored row of each main table `X` with the constants of a pattern `κ X`, so that it looks like a decoy. If the patterns
happen to satisfy the terms along a long path of the canonical tree, then a decoder who looks for the first compatible term is led
to one uncolored row after another. This is Razborov's encoding argument. The decoder makes choices instead of reading advice.
-/
namespace DepthHierarchy.Switching
open ProofSystems Complexity Classical
variable {V W Table : Type}

/-- What the argument needs to know about the variables `W` of the lifted formula. -/
structure Layout (τ : CNF V) (W Table : Type) where
  /-- The main table from which a value variable gets its value. -/
  home : W → Table
  /-- The literal that a value variable holds if its row is uncolored. -/
  hidden : W → Option (Literal V)
  /-- The constant that it holds if its row is a decoy with the given pattern. -/
  bit : W → Fin 10 → Bool
  /-- A table hides at most three variables. -/
  few : ∀ X, ∃ Y : Finset V, Y.card ≤ 3 ∧ ∀ w l, home w = X → hidden w = some l → l.1 ∈ Y
  /-- As long as no clause is falsified, some decoys have the same values as the uncolored row. -/
  imitate : ∀ π, LocallyConsistent τ π → ∀ X, ∃ p, ∀ w l b,
    home w = X → hidden w = some l → (Image.lit l).Is π b → bit w p = b

namespace Layout
variable {τ : CNF V} (L : Layout τ W Table) (ρ : Projection W V) (κ : Table → Fin 10) (F : DNF W)

/-- `ρ` maps each variable to a constant or to its hidden literal. -/
def Fits : Prop := ∀ w l, ρ w = .lit l → L.hidden w = some l

/-- The tables whose uncolored row the term `t` meets. -/
noncomputable def met (t : List (Literal W)) : Finset Table :=
  (t.toFinset.filter fun l => ∃ x, ρ l.1 = .lit x).image fun l => L.home l.1

/-- The projection `ρ_U`, in which the uncolored rows of the tables outside `U` are filled with the patterns `κ`. -/
noncomputable def fill (U : Finset Table) : Projection W V := fun w =>
  match ρ w with
  | .const c => .const c
  | .lit l => if L.home w ∈ U then .lit l else .const (L.bit w (κ (L.home w)))

/-- `Finds n g U π`: a decoder at the node `π`, who knows the uncolored rows of the tables in `U`, can find `g` more of them in `n`
steps. In each step it looks at the first compatible term. Either one of its literals lies in a new uncolored row, or the decoder
answers the next query. -/
def Finds : (n g : ℕ) → Finset Table → Set (Literal V) → Prop
  | 0, g, _, _ => g = 0
  | _ + 1, 0, _, _ => True
  | n + 1, g + 1, U, π => ∃ t, firstTerm τ (L.fill ρ κ U) F π = some t ∧
      ((∃ X ∈ L.met ρ t, X ∉ U ∧ Finds n g (insert X U) π) ∨
        ∃ y b, nextQuery (L.fill ρ κ U) π t = some y ∧ Finds n (g + 1) U (insert (y, b) π))

variable {L ρ κ F} {t : List (Literal W)} {ts : List (List (Literal W))} {U : Finset Table} {π : Set (Literal V)}

theorem mem_met {X} : X ∈ L.met ρ t ↔ ∃ l ∈ t, (∃ x, ρ l.1 = .lit x) ∧ L.home l.1 = X := by
  simp only [met, Finset.mem_image, Finset.mem_filter, List.mem_toFinset, and_assoc]

theorem met_nil : L.met ρ [] = ∅ := by ext X; simp [mem_met]

theorem met_append (s t : List (Literal W)) : L.met ρ (s ++ t) = L.met ρ s ∪ L.met ρ t := by
  ext X
  simp only [Finset.mem_union, mem_met, List.mem_append, or_and_right, exists_or]

/-- The decoder sees a term as it really is, once it has found all the uncolored rows that the term meets. -/
theorem fill_of_met_subset (h : L.met ρ t ⊆ U) : ∀ l ∈ t, L.fill ρ κ U l.1 = ρ l.1 := by
  intro l hl
  unfold fill
  rcases image : ρ l.1 with c | x
  · rfl
  · exact if_pos (h (mem_met.2 ⟨l, hl, ⟨x, image⟩, rfl⟩))

/-- A path with `h` queries meets at least `h / 3` tables. -/
theorem length_le_met (fits : L.Fits ρ) (p : Path τ ρ F π ts) : ts.length ≤ (L.met ρ ts.flatten).card * 3 := by
  obtain ⟨Y, card, queried⟩ := p.queries
  choose vars three mem using L.few
  refine card ▸ (Finset.card_le_card fun y hy => ?_).trans (Finset.card_biUnion_le_card_mul _ vars 3 fun X _ => three X)
  obtain ⟨⟨l, hl, s, image⟩, -⟩ := queried y hy
  exact Finset.mem_biUnion.2 ⟨_, mem_met.2 ⟨l, hl, ⟨_, image⟩, rfl⟩, mem _ _ _ rfl (fits _ _ image)⟩

/-- Equation (14.3): with the right patterns in the rows that it meets, a compatible term stays compatible. -/
theorem exists_patterns (fits : L.Fits ρ) (compatible : Compatible τ ρ π t) :
    ∃ β : Table → Fin 10, ∀ κ U, (∀ X ∈ L.met ρ t, X ∉ U → κ X = β X) → Compatible τ (L.fill ρ κ U) π t := by
  obtain ⟨π', sub, consistent, holds⟩ := compatible
  choose β imitates using L.imitate π' consistent
  refine ⟨β, fun κ U right => ⟨π', sub, consistent, fun l hl => ?_⟩⟩
  have holds := holds l hl
  unfold fill
  rcases image : ρ l.1 with c | x <;> rw [image] at holds
  · exact holds
  · dsimp only
    split
    next => exact holds
    next unknown =>
      rw [right _ (mem_met.2 ⟨l, hl, ⟨x, image⟩, rfl⟩) unknown]
      exact imitates _ _ _ _ rfl (fits _ _ image) holds

/-- **Decoding.** With the right patterns in the tables that a path meets, the decoder finds as many uncolored rows as there are
such tables. Here `S` holds the tables that were met before the node `π`. -/
theorem finds_of_path (fits : L.Fits ρ) (p : Path τ ρ F π ts) (S : Finset Table) :
    ∃ β : Table → Fin 10, ∀ κ, (∀ X ∈ L.met ρ ts.flatten, X ∉ S → κ X = β X) →
      ∀ g U, S ⊆ U → U.card + g ≤ (S ∪ L.met ρ ts.flatten).card → L.Finds ρ κ F (ts.length + g) g U π := by
  induction p generalizing S with
  | nil =>
    refine ⟨fun _ => 0, fun κ _ g U sub room => ?_⟩
    have := Finset.card_le_card sub
    rw [List.flatten_nil, met_nil, Finset.union_empty] at room
    obtain rfl : g = 0 := by omega
    rfl
  | @cons π t y ts b first query _ later =>
    obtain ⟨β, alive⟩ := exists_patterns fits (firstTerm_compatible first)
    obtain ⟨β', later⟩ := later (S ∪ L.met ρ t)
    rw [List.flatten_cons, met_append, ← Finset.union_assoc]
    refine ⟨fun X => if X ∈ L.met ρ t then β X else β' X, fun κ right g => ?_⟩
    induction g with
    | zero => exact fun _ _ _ => trivial
    | succ g ih =>
      intro U sub room
      -- The term `t` of the path is still compatible, so the decoder finds some term `t'`.
      have alive := alive κ U fun X hX unknown =>
        (right X (Finset.mem_union_left _ hX) fun h => unknown (sub h)).trans (if_pos hX)
      obtain ⟨t', first'⟩ : ∃ t', firstTerm τ (L.fill ρ κ U) F π = some t' :=
        Option.ne_none_iff_exists'.1 fun none => firstTerm_eq_none.1 none t (firstTerm_mem first) alive
      refine ⟨t', first', ?_⟩
      by_cases seen : L.met ρ t' ⊆ U
      · -- It meets no new uncolored row. Then it is `t`, and the decoder follows the path.
        have same := fill_of_met_subset (κ := κ) seen
        obtain rfl := firstTerm_unique first first' alive ((compatible_congr same).1 (firstTerm_compatible first'))
        have := later κ (fun X hX new => (right X (Finset.mem_union_right _ hX) fun h => new (Finset.mem_union_left _ h)).trans
          (if_neg fun h => new (Finset.mem_union_right _ h))) (g + 1) U (Finset.union_subset sub seen) room
        rw [← Nat.add_assoc, Nat.add_right_comm] at this
        exact .inr ⟨y, b, (nextQuery_congr same).trans query, this⟩
      · -- It meets a new one.
        obtain ⟨X, hX, new⟩ := Finset.not_subset.1 seen
        have := Finset.card_insert_le X U
        exact .inl ⟨X, hX, new, ih _ (sub.trans (Finset.subset_insert _ _)) (by omega)⟩

end Layout
end DepthHierarchy.Switching
end

-- Shared.Probability.Definitions
section
/-!
# Finite probability distributions

A `Law α` is a probability distribution on `α` with finite support. The type `α` itself may be infinite. A random
variable is a function `X` on a type that carries a law `μ`, and its distribution is `μ.map X`. The probabilities are
arbitrary real numbers, and a law says nothing about how it can be sampled.

The laws on a type are exactly Mathlib's `PMF`s of finite support (`Law.equivPMF`, in `Shared.Probability.PMF`), but
their probabilities and expectations are real numbers and need no measurability. `Shared.Probability.Measure.Comparison`
identifies products, conditioning, independence and the standard laws with Mathlib's.
-/

noncomputable section

/-- A probability distribution with finite support, given by its expectations: there are finitely many outcomes
`x i`, with probabilities `p i`, and `ex φ` is the mean of `φ`. -/
structure Law (α : Type*) where
  /-- The expectation of a real function. -/
  ex : (α → ℝ) → ℝ
  isAverage : ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (x : ι → α),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ ∀ φ, ex φ = ∑ i, p i * φ (x i)

variable {α β γ ι : Type*}

namespace Law

/-! ## Probabilities -/

open Classical in
/-- The probability of an event. -/
def pr (μ : Law α) (E : α → Prop) : ℝ := μ.ex fun a => if E a then 1 else 0

/-- The probability of one outcome. -/
def mass (μ : Law α) (a : α) : ℝ := μ.pr (· = a)

theorem finite_support (μ : Law α) : {a | μ.mass a ≠ 0}.Finite := by
  obtain ⟨ι, _, p, x, -, -, h⟩ := μ.isAverage
  refine (Set.finite_range x).subset fun a ha => ?_
  by_contra hx
  exact ha ((h _).trans (Finset.sum_eq_zero fun i _ => by rw [if_neg fun e => hx ⟨i, e⟩, mul_zero]))

/-- The outcomes of nonzero probability. -/
def support (μ : Law α) : Finset α := μ.finite_support.toFinset

/-- The expectation is the usual weighted sum. -/
theorem ex_eq_sum_support (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a ∈ μ.support, μ.mass a * φ a := by
  classical
  obtain ⟨ι, _, p, x, -, -, h⟩ := μ.isAverage
  rw [Finset.sum_subset (Finset.subset_union_left (s₂ := Finset.univ.image x)) fun a _ ha => by
    rw [show μ.mass a = 0 by simpa [support] using ha, zero_mul]]
  simp only [mass, pr, h, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

theorem mass_nonneg (μ : Law α) (a : α) : 0 ≤ μ.mass a := by
  obtain ⟨ι, _, p, x, hp, -, h⟩ := μ.isAverage
  exact (h _).ge.trans' (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (by split_ifs <;> norm_num))

theorem sum_support_mass (μ : Law α) : ∑ a ∈ μ.support, μ.mass a = 1 := by
  obtain ⟨ι, _, p, x, -, hp, h⟩ := μ.isAverage
  simpa [h, hp] using (μ.ex_eq_sum_support fun _ => 1).symm

/-- The variance of a real random variable. -/
def variance (μ : Law α) (X : α → ℝ) : ℝ := μ.ex fun a => (X a - μ.ex X) ^ 2

/-! ## Building laws -/

/-- The law that gives probability `p a` to each `a` in `s`. -/
def ofFinset (s : Finset α) (p : α → ℝ) (nonneg : ∀ a ∈ s, 0 ≤ p a) (total : ∑ a ∈ s, p a = 1) : Law α where
  ex φ := ∑ a ∈ s, p a * φ a
  isAverage :=
    have sum (f : α → ℝ) : ∑ a ∈ s, f a = ∑ i, f (s.equivFin.symm i) :=
      (Finset.sum_coe_sort s f).symm.trans (Equiv.sum_comp s.equivFin.symm fun a => f a).symm
    ⟨Fin s.card, inferInstance, fun i => p (s.equivFin.symm i), fun i => s.equivFin.symm i,
      fun i => nonneg _ (s.equivFin.symm i).2, (sum p).symm.trans total, fun _ => sum _⟩

/-- The law that always gives `a`. -/
protected def pure (a : α) : Law α where
  ex φ := φ a
  isAverage := ⟨Unit, inferInstance, fun _ => 1, fun _ => a, by simp⟩

/-- Draw `a` from `μ`, and then draw from `f a`. -/
protected def bind (μ : Law α) (f : α → Law β) : Law β where
  ex φ := μ.ex fun a => (f a).ex φ
  isAverage := by
    obtain ⟨ι, _, p, x, p0, p1, hp⟩ := μ.isAverage
    choose κ fin q y q0 q1 hq using fun i => (f (x i)).isAverage
    refine ⟨Σ i, κ i, inferInstance, fun k => p k.1 * q k.1 k.2, fun k => y k.1 k.2,
      fun k => mul_nonneg (p0 _) (q0 _ _), ?_, fun φ => ?_⟩
    · simp only [Fintype.sum_sigma, ← Finset.mul_sum, q1, mul_one, p1]
    · simp only [Fintype.sum_sigma, hp, hq, Finset.mul_sum, mul_assoc]

/-- The law of `f a`, for `a` drawn from `μ`. -/
def map (μ : Law α) (f : α → β) : Law β := μ.bind fun a => Law.pure (f a)

/-- Experiments can be written in `do` notation. -/
instance : Monad Law where
  pure := Law.pure
  bind := Law.bind

/-- The law of two independent samples. -/
def prod (μ : Law α) (ν : Law β) : Law (α × β) := μ.bind fun a => ν.map fun b => (a, b)

open Classical in
/-- The law of independent samples, one from each `μ i`. -/
def pi [Finite ι] {α : ι → Type*} (μ : ∀ i, Law (α i)) : Law (∀ i, α i) :=
  letI := Fintype.ofFinite ι
  ofFinset (Fintype.piFinset fun i => (μ i).support) (fun x => ∏ i, (μ i).mass (x i))
    (fun _ _ => Finset.prod_nonneg fun _ _ => mass_nonneg _ _)
    (by rw [← Finset.prod_univ_sum]; exact Finset.prod_eq_one fun i _ => sum_support_mass _)

/-- The law of independent samples from `μ`, one for each element of `ι`. -/
abbrev iid (μ : Law α) (ι : Type*) [Finite ι] : Law (ι → α) := pi fun _ => μ

open Classical in
/-- The law `μ` conditioned on `E`. It is meaningful only if `0 < μ.pr E`; otherwise it is `μ` itself. -/
protected def cond (μ : Law α) (E : α → Prop) : Law α :=
  if h : 0 < μ.pr E then
    ofFinset μ.support (fun a => μ.mass a * (if E a then 1 else 0) / μ.pr E)
      (fun a _ => div_nonneg (mul_nonneg (μ.mass_nonneg a) (by split_ifs <;> norm_num)) h.le)
      (by rw [← Finset.sum_div, ← ex_eq_sum_support]; exact div_self h.ne')
  else μ

end Law

/-! ## Standard laws -/

/-- The uniform law on a nonempty finite set. -/
def unifOn (s : Finset α) (h : s.Nonempty) : Law α :=
  .ofFinset s (fun _ => (s.card : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [h.ne_empty])

/-- The uniform law on a nonempty finite type. -/
def unif (Ω : Type*) [Finite Ω] [Nonempty Ω] : Law Ω :=
  letI := Fintype.ofFinite Ω
  unifOn Finset.univ Finset.univ_nonempty

/-- The law of a function of uniform coins. -/
def law {Ω : Type*} [Finite Ω] [Nonempty Ω] (X : Ω → α) : Law α := (unif Ω).map X

/-- A coin that shows `true` with probability `p`. A value of `p` outside `[0, 1]` counts as the nearer end. -/
def coin (p : ℝ) : Law Bool :=
  .ofFinset Finset.univ (fun b => if b then max 0 (min 1 p) else 1 - max 0 (min 1 p))
    (fun b _ => by cases b <;> simp) (by simp)

/-- A bit that is 1 with probability `p`. -/
def bernoulliBit (p : ℝ) : Law (ZMod 2) := (coin p).map fun b => if b then 1 else 0

/-- Independent bits, each of which is 1 with probability `p`. -/
def bernoulliBits (ι : Type*) [Finite ι] (p : ℝ) : Law (ι → ZMod 2) := (bernoulliBit p).iid ι

/-- The random set that contains each element independently with probability `p`. -/
def randomSubset (ι : Type*) [Fintype ι] (p : ℝ) : Law (Finset ι) :=
  ((coin p).iid ι).map fun b => Finset.univ.filter fun i => b i

/-- The number of successes in `n` independent trials with success probability `p`. -/
def binomial (n : ℕ) (p : ℝ) : Law ℕ := (randomSubset (Fin n) p).map Finset.card

/-! ## Statistical distance -/

/-- Statistical (total variation) distance: the largest difference between the probabilities of an event. -/
def statDist (μ ν : Law α) : ℝ := ⨆ E : α → Prop, |μ.pr E - ν.pr E|

/-- The two laws are within statistical distance `ε`. -/
def Close (ε : ℝ) (μ ν : Law α) : Prop := ∀ E : α → Prop, |μ.pr E - ν.pr E| ≤ ε

namespace Law

/-- `π` is a coupling of `μ` and `ν`. -/
def IsCoupling (π : Law (α × β)) (μ : Law α) (ν : Law β) : Prop := π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- The probability that two independent samples are equal. -/
def collision (μ : Law α) : ℝ := μ.ex μ.mass

/-! ## Independence -/

variable {Ω : Type*}

/-- The random variables `X` and `Y` are independent. -/
def Indep (μ : Law Ω) (X : Ω → α) (Y : Ω → β) : Prop := (μ.map fun ω => (X ω, Y ω)) = (μ.map X).prod (μ.map Y)

/-- `X` and `Y` are independent given `Z`. In other words, `X → Z → Y` is a Markov chain. -/
def CondIndep (μ : Law Ω) (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) : Prop :=
  ∀ z, 0 < μ.pr (Z · = z) → (μ.cond (Z · = z)).Indep X Y

/-- The random variables `X i` are mutually independent. -/
def MutuallyIndep [Finite ι] {α : ι → Type*} (μ : Law Ω) (X : ∀ i, Ω → α i) : Prop :=
  (μ.map fun ω i => X i ω) = pi fun i => μ.map (X i)

/-- Any `k` or fewer coordinates are independent and uniform. -/
def KWiseUniform [Finite α] [Nonempty α] (μ : Law (ι → α)) (k : ℕ) : Prop :=
  ∀ S : Finset ι, S.card ≤ k → (μ.map fun x (i : S) => x i) = unif (S → α)

/-- A random function is a universal hash function: distinct inputs collide with probability at most `1 / |β|`.
For a keyed family `h : K → α → β` with a uniform key, the random function is `law h`. -/
def IsUniversalHash [Finite β] (H : Law (α → β)) : Prop :=
  ∀ x y, x ≠ y → (H.pr fun h => h x = h y) ≤ 1 / Nat.card β

end Law



end
end

-- Shared.Probability.Expectation
section
/-! # The rules for expectations and probabilities -/

noncomputable section

namespace Law

variable {α β γ ι : Type*}

/-! ## Linearity -/

theorem ext' {μ ν : Law α} (h : ∀ φ, μ.ex φ = ν.ex φ) : μ = ν := by
  obtain ⟨μ, _⟩ := μ
  obtain ⟨ν, _⟩ := ν
  obtain rfl : μ = ν := funext h
  rfl

theorem ex_congr (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a = ψ a) : μ.ex φ = μ.ex ψ := congrArg μ.ex (funext h)
theorem ex_congr_support (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support, φ a = ψ a) : μ.ex φ = μ.ex ψ := by
  simp only [ex_eq_sum_support]
  exact Finset.sum_congr rfl fun a ha => by rw [h a ha]
@[simp] theorem ex_const (μ : Law α) (c : ℝ) : (μ.ex fun _ => c) = c := by
  rw [ex_eq_sum_support, ← Finset.sum_mul, sum_support_mass, one_mul]
theorem ex_add (μ : Law α) (φ ψ : α → ℝ) : (μ.ex fun a => φ a + ψ a) = μ.ex φ + μ.ex ψ := by
  simp only [ex_eq_sum_support, mul_add, Finset.sum_add_distrib]
theorem ex_sub (μ : Law α) (φ ψ : α → ℝ) : (μ.ex fun a => φ a - ψ a) = μ.ex φ - μ.ex ψ := by
  simp only [ex_eq_sum_support, mul_sub, Finset.sum_sub_distrib]
theorem ex_neg (μ : Law α) (φ : α → ℝ) : (μ.ex fun a => -φ a) = -μ.ex φ := by
  simp only [ex_eq_sum_support, mul_neg, Finset.sum_neg_distrib]
theorem ex_const_mul (μ : Law α) (c : ℝ) (φ : α → ℝ) : (μ.ex fun a => c * φ a) = c * μ.ex φ := by
  simp only [ex_eq_sum_support, Finset.mul_sum, mul_left_comm c]
theorem ex_mul_const (μ : Law α) (φ : α → ℝ) (c : ℝ) : (μ.ex fun a => φ a * c) = μ.ex φ * c := by
  simp only [ex_eq_sum_support, Finset.sum_mul, mul_assoc]
theorem ex_div_const (μ : Law α) (φ : α → ℝ) (c : ℝ) : (μ.ex fun a => φ a / c) = μ.ex φ / c := by
  simp only [div_eq_mul_inv, ex_mul_const]
theorem ex_sum (μ : Law α) (s : Finset ι) (φ : ι → α → ℝ) :
    (μ.ex fun a => ∑ i ∈ s, φ i a) = ∑ i ∈ s, μ.ex (φ i) := by
  simp only [ex_eq_sum_support, Finset.mul_sum]
  exact Finset.sum_comm
/-- Two expectations may be exchanged. -/
theorem ex_comm (μ : Law α) (ν : Law β) (f : α → β → ℝ) :
    (μ.ex fun a => ν.ex fun b => f a b) = ν.ex fun b => μ.ex fun a => f a b := by
  simp only [μ.ex_eq_sum_support, ex_sum, ex_const_mul]
/-- An expectation, split according to the value of a statistic `c`. -/
theorem ex_comp_mul [DecidableEq β] (μ : Law α) {c : α → β} {S : Finset β} (hc : ∀ a, c a ∈ S) (h : β → ℝ)
    (σ : α → ℝ) : (μ.ex fun a => h (c a) * σ a) = ∑ k ∈ S, h k * μ.ex fun a => if c a = k then σ a else 0 := by
  simp only [← μ.ex_const_mul, ← μ.ex_sum, mul_ite, mul_zero, Finset.sum_ite_eq, hc, ite_true]

/-! ## The support and the masses -/

theorem pr_eq (μ : Law α) (E : α → Prop) [DecidablePred E] : μ.pr E = μ.ex fun a => if E a then 1 else 0 :=
  μ.ex_congr fun a => by split_ifs <;> rfl
theorem mass_def (μ : Law α) (a : α) : μ.mass a = μ.pr (· = a) := rfl
theorem mem_support {μ : Law α} {a : α} : a ∈ μ.support ↔ μ.mass a ≠ 0 := by simp [support]
theorem mem_support_iff_pos {μ : Law α} {a : α} : a ∈ μ.support ↔ 0 < μ.mass a :=
  mem_support.trans ⟨fun h => lt_of_le_of_ne (μ.mass_nonneg a) h.symm, fun h => h.ne'⟩
theorem mass_pos {μ : Law α} {a : α} (h : a ∈ μ.support) : 0 < μ.mass a := mem_support_iff_pos.1 h
theorem mass_eq_zero {μ : Law α} {a : α} (h : a ∉ μ.support) : μ.mass a = 0 := not_not.1 (mt mem_support.2 h)
theorem support_nonempty (μ : Law α) : μ.support.Nonempty :=
  Finset.nonempty_iff_ne_empty.2 fun h => by simpa [h] using μ.sum_support_mass
protected theorem nonempty (μ : Law α) : Nonempty α := ⟨μ.support_nonempty.choose⟩
theorem ex_eq_sum_of_subset (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) (φ : α → ℝ) :
    μ.ex φ = ∑ a ∈ s, μ.mass a * φ a :=
  (μ.ex_eq_sum_support φ).trans (Finset.sum_subset h fun a _ ha => by rw [mass_eq_zero ha, zero_mul])
theorem ex_eq_sum_mass [Fintype α] (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a, μ.mass a * φ a :=
  μ.ex_eq_sum_of_subset (Finset.subset_univ _) φ
theorem ex_eq_sum [Fintype α] (μ : Law α) (φ : α → ℝ) : μ.ex φ = ∑ a, μ.pr (· = a) * φ a := μ.ex_eq_sum_mass φ
theorem sum_mass_of_subset (μ : Law α) {s : Finset α} (h : μ.support ⊆ s) : ∑ a ∈ s, μ.mass a = 1 := by
  simpa using (μ.ex_eq_sum_of_subset h fun _ => 1).symm
@[simp] theorem sum_mass [Fintype α] (μ : Law α) : ∑ a, μ.mass a = 1 := μ.sum_mass_of_subset (Finset.subset_univ _)
theorem sum_pr [Fintype α] (μ : Law α) : ∑ a, μ.pr (· = a) = 1 := μ.sum_mass
theorem ex_sub_ex [Fintype α] (μ ν : Law α) (φ : α → ℝ) :
    μ.ex φ - ν.ex φ = ∑ a, (μ.pr (· = a) - ν.pr (· = a)) * φ a := by
  simp only [μ.ex_eq_sum φ, ν.ex_eq_sum φ, sub_mul, Finset.sum_sub_distrib]
/-- A law is determined by its masses. -/
theorem ext_mass {μ ν : Law α} (h : ∀ a, μ.mass a = ν.mass a) : μ = ν := by
  have : μ.support = ν.support := Finset.ext fun a => by rw [mem_support, mem_support, h]
  exact ext' fun φ => by simp only [ex_eq_sum_support, this, h]
theorem ext_pr {μ ν : Law α} (h : ∀ a, μ.pr (· = a) = ν.pr (· = a)) : μ = ν := ext_mass h
instance [Subsingleton α] : Subsingleton (Law α) := ⟨fun μ ν => ext' fun φ => by
  obtain ⟨a⟩ := μ.nonempty
  rw [show φ = fun _ => φ a from funext fun _ => congrArg φ (Subsingleton.elim _ _), μ.ex_const, ν.ex_const]⟩
instance [Nonempty α] : Nonempty (Law α) := ‹Nonempty α›.map Law.pure

theorem ex_ofFinset (s : Finset α) (p : α → ℝ) (h0 h1) (φ : α → ℝ) :
    (ofFinset s p h0 h1).ex φ = ∑ a ∈ s, p a * φ a := rfl
theorem mass_ofFinset [DecidableEq α] (s : Finset α) (p : α → ℝ) (h0 h1) (a : α) :
    (ofFinset s p h0 h1).mass a = if a ∈ s then p a else 0 := by
  rw [mass, pr_eq, ex_ofFinset]
  simp
/-- The law on a finite type with given masses. -/
def ofMass [Fintype α] (p : α → ℝ) (nonneg : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1) : Law α :=
  ofFinset Finset.univ p (fun a _ => nonneg a) total
theorem ex_ofMass [Fintype α] (p : α → ℝ) (h0 h1) (φ : α → ℝ) : (ofMass p h0 h1).ex φ = ∑ a, p a * φ a := rfl
@[simp] theorem mass_ofMass [Fintype α] (p : α → ℝ) (h0 h1) (a : α) : (ofMass p h0 h1).mass a = p a := by
  classical
  simp [ofMass, mass_ofFinset]

/-! ## Order -/

theorem ex_mono_support (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support, φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ := by
  simp only [ex_eq_sum_support]
  exact Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.mass_nonneg a)
theorem ex_lt_ex (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a ∈ μ.support, φ a ≤ ψ a) (lt : ∃ a ∈ μ.support, φ a < ψ a) :
    μ.ex φ < μ.ex ψ := by
  simp only [ex_eq_sum_support]
  obtain ⟨a, ha, lt⟩ := lt
  exact Finset.sum_lt_sum (fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.mass_nonneg a))
    ⟨a, ha, mul_lt_mul_of_pos_left lt (mass_pos ha)⟩
theorem ex_mono (μ : Law α) {φ ψ : α → ℝ} (h : ∀ a, φ a ≤ ψ a) : μ.ex φ ≤ μ.ex ψ :=
  μ.ex_mono_support fun a _ => h a
theorem ex_le_const_support (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a ∈ μ.support, φ a ≤ c) : μ.ex φ ≤ c :=
  (μ.ex_mono_support h).trans_eq (μ.ex_const c)
theorem const_le_ex_support (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a ∈ μ.support, c ≤ φ a) : c ≤ μ.ex φ :=
  (μ.ex_const c).ge.trans (μ.ex_mono_support h)
theorem ex_le_const (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, φ a ≤ c) : μ.ex φ ≤ c :=
  μ.ex_le_const_support fun a _ => h a
theorem const_le_ex (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, c ≤ φ a) : c ≤ μ.ex φ :=
  μ.const_le_ex_support fun a _ => h a
theorem ex_nonneg (μ : Law α) (φ : α → ℝ) (h : ∀ a, 0 ≤ φ a) : 0 ≤ μ.ex φ := μ.const_le_ex h
theorem ex_one (μ : Law α) : (μ.ex fun _ => 1) = 1 := μ.ex_const 1
theorem mass_mul_le_ex (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) (a : α) : μ.mass a * φ a ≤ μ.ex φ := by
  classical
  rw [mass, pr_eq, ← ex_mul_const]
  exact μ.ex_mono fun b => by by_cases e : b = a <;> simp [e, h]
/-- Averaging: some possible outcome is at most the mean. -/
theorem exists_mem_le_ex (μ : Law α) (φ : α → ℝ) : ∃ a ∈ μ.support, φ a ≤ μ.ex φ := by
  obtain ⟨a, ha, h⟩ := μ.support.exists_min_image φ μ.support_nonempty
  exact ⟨a, ha, μ.const_le_ex_support h⟩
/-- Averaging: some possible outcome is at least the mean. -/
theorem exists_mem_ex_le (μ : Law α) (φ : α → ℝ) : ∃ a ∈ μ.support, μ.ex φ ≤ φ a := by
  obtain ⟨a, ha, h⟩ := μ.support.exists_max_image φ μ.support_nonempty
  exact ⟨a, ha, μ.ex_le_const_support h⟩
theorem exists_le_ex (μ : Law α) (φ : α → ℝ) : ∃ a, φ a ≤ μ.ex φ := (μ.exists_mem_le_ex φ).imp fun _ h => h.2
theorem exists_ex_le (μ : Law α) (φ : α → ℝ) : ∃ a, μ.ex φ ≤ φ a := (μ.exists_mem_ex_le φ).imp fun _ h => h.2
theorem ex_pos (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 < φ a) : 0 < μ.ex φ :=
  (μ.exists_le_ex φ).elim fun a ha => (h a).trans_le ha
theorem ex_eq_zero_iff (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) : μ.ex φ = 0 ↔ ∀ a ∈ μ.support, φ a = 0 := by
  refine ⟨fun e a ha => ?_, fun e => (μ.ex_congr_support e).trans (μ.ex_const 0)⟩
  by_contra ne
  exact ((mul_pos (mass_pos ha) (lt_of_le_of_ne (h a) (Ne.symm ne))).trans_le (μ.mass_mul_le_ex h a)).ne' e
theorem abs_ex_le (μ : Law α) (φ : α → ℝ) : |μ.ex φ| ≤ μ.ex fun a => |φ a| := by
  rw [abs_le, ← ex_neg]
  exact ⟨μ.ex_mono fun a => neg_abs_le _, μ.ex_mono fun a => le_abs_self _⟩
theorem abs_ex_le_const (μ : Law α) {φ : α → ℝ} {c : ℝ} (h : ∀ a, |φ a| ≤ c) : |μ.ex φ| ≤ c :=
  (μ.abs_ex_le φ).trans (μ.ex_le_const h)
theorem abs_ex_sub_le (μ : Law α) {φ ψ e : α → ℝ} (h : ∀ a, |φ a - ψ a| ≤ e a) : |μ.ex φ - μ.ex ψ| ≤ μ.ex e :=
  μ.ex_sub φ ψ ▸ (μ.abs_ex_le _).trans (μ.ex_mono h)
theorem abs_ex_sub_le_const (μ : Law α) {φ ψ : α → ℝ} {c : ℝ} (h : ∀ a, |φ a - ψ a| ≤ c) : |μ.ex φ - μ.ex ψ| ≤ c :=
  μ.ex_const c ▸ μ.abs_ex_sub_le h
theorem abs_ex_sub_const_le (μ : Law α) {φ : α → ℝ} {b c : ℝ} (h : ∀ a, |φ a - b| ≤ c) : |μ.ex φ - b| ≤ c :=
  μ.ex_const b ▸ μ.abs_ex_sub_le_const h

/-! ## Second moments -/

theorem variance_nonneg (μ : Law α) (X : α → ℝ) : 0 ≤ μ.variance X := μ.ex_nonneg _ fun _ => sq_nonneg _
theorem variance_eq (μ : Law α) (X : α → ℝ) : μ.variance X = (μ.ex fun a => X a ^ 2) - μ.ex X ^ 2 := by
  simp only [variance, sub_sq, ex_add, ex_sub, ex_mul_const, ex_const_mul, ex_const]
  ring
theorem ex_sq_le (μ : Law α) (φ : α → ℝ) : μ.ex φ ^ 2 ≤ μ.ex fun a => φ a ^ 2 :=
  sub_nonneg.1 (μ.variance_eq φ ▸ μ.variance_nonneg φ)
theorem ex_sub_ex_sq_le (μ : Law α) {u : α → ℝ} (hu : ∀ a, |u a| ≤ 1) : (μ.ex fun a => (u a - μ.ex u) ^ 2) ≤ 1 :=
  (μ.variance_eq u).trans_le ((sub_le_self _ (sq_nonneg _)).trans
    (μ.ex_le_const fun a => (sq_le_one_iff_abs_le_one _).2 (hu a)))
/-- The Cauchy–Schwarz inequality. -/
theorem ex_mul_sq_le (μ : Law α) (φ ψ : α → ℝ) :
    (μ.ex fun a => φ a * ψ a) ^ 2 ≤ (μ.ex fun a => φ a ^ 2) * μ.ex fun a => ψ a ^ 2 := by
  have h : 0 ≤ μ.ex fun a => μ.ex fun b => φ a ^ 2 * ψ b ^ 2 + ψ a ^ 2 * φ b ^ 2 - 2 * ((φ a * ψ a) * (φ b * ψ b)) :=
    μ.ex_nonneg _ fun a => μ.ex_nonneg _ fun b => by linarith [sq_nonneg (φ a * ψ b - ψ a * φ b)]
  simp only [ex_add, ex_sub, ex_const_mul, ex_mul_const] at h
  linarith

/-! ## Experiments -/

@[simp] theorem ex_pure (a : α) (φ : α → ℝ) : (Law.pure a).ex φ = φ a := rfl
@[simp] theorem ex_bind (μ : Law α) (f : α → Law β) (φ : β → ℝ) : (μ.bind f).ex φ = μ.ex fun a => (f a).ex φ := rfl
@[simp] theorem ex_map (μ : Law α) (f : α → β) (φ : β → ℝ) : (μ.map f).ex φ = μ.ex fun a => φ (f a) := rfl
@[simp] theorem pr_map (μ : Law α) (f : α → β) (E : β → Prop) : (μ.map f).pr E = μ.pr fun a => E (f a) := rfl
@[simp] theorem pr_bind (μ : Law α) (f : α → Law β) (E : β → Prop) : (μ.bind f).pr E = μ.ex fun a => (f a).pr E := rfl
theorem pr_pure (a : α) (E : α → Prop) [Decidable (E a)] : (Law.pure a).pr E = if E a then 1 else 0 := by
  rw [pr, ex_pure]
  split_ifs <;> rfl
theorem mass_pure [DecidableEq α] (a b : α) : (Law.pure a).mass b = if a = b then 1 else 0 := pr_pure a (· = b)
theorem mass_map (μ : Law α) (f : α → β) (b : β) : (μ.map f).mass b = μ.pr (f · = b) := rfl
theorem mass_bind (μ : Law α) (f : α → Law β) (b : β) : (μ.bind f).mass b = μ.ex fun a => (f a).mass b := rfl
theorem mass_map_of_injective (μ : Law α) {f : α → β} (h : Function.Injective f) (a : α) :
    (μ.map f).mass (f a) = μ.mass a := by simp only [mass, pr_map, h.eq_iff]
@[simp] protected theorem pure_bind (a : α) (f : α → Law β) : (Law.pure a).bind f = f a := rfl
@[simp] protected theorem bind_pure (μ : Law α) : μ.bind Law.pure = μ := rfl
@[simp] protected theorem map_pure (a : α) (f : α → β) : (Law.pure a).map f = Law.pure (f a) := rfl
protected theorem bind_pure_comp (μ : Law α) (f : α → β) : (μ.bind fun a => Law.pure (f a)) = μ.map f := rfl
@[simp] theorem bind_bind (μ : Law α) (f : α → Law β) (g : β → Law γ) :
    (μ.bind f).bind g = μ.bind fun a => (f a).bind g := rfl
@[simp] theorem map_map (μ : Law α) (f : α → β) (g : β → γ) : (μ.map f).map g = μ.map fun a => g (f a) := rfl
@[simp] protected theorem map_bind (μ : Law α) (f : α → β) (g : β → Law γ) :
    (μ.map f).bind g = μ.bind fun a => g (f a) := rfl
@[simp] theorem bind_map (μ : Law α) (f : α → Law β) (g : β → γ) :
    (μ.bind f).map g = μ.bind fun a => (f a).map g := rfl
@[simp] theorem map_id (μ : Law α) : (μ.map fun a => a) = μ := rfl
@[simp] theorem map_id' (μ : Law α) : μ.map id = μ := rfl
@[simp] theorem bind_const (μ : Law α) (ν : Law β) : (μ.bind fun _ => ν) = ν := ext' fun _ => μ.ex_const _
@[simp] protected theorem map_const (μ : Law α) (b : β) : (μ.map fun _ => b) = Law.pure b := μ.bind_const _
protected theorem bind_congr (μ : Law α) {f g : α → Law β} (h : ∀ a, f a = g a) : μ.bind f = μ.bind g :=
  congrArg _ (funext h)
protected theorem map_congr (μ : Law α) {f g : α → β} (h : ∀ a, f a = g a) : μ.map f = μ.map g := congrArg _ (funext h)
theorem bind_congr_support (μ : Law α) {f g : α → Law β} (h : ∀ a ∈ μ.support, f a = g a) : μ.bind f = μ.bind g :=
  ext' fun φ => μ.ex_congr_support fun a ha => by rw [h a ha]
theorem map_congr_support (μ : Law α) {f g : α → β} (h : ∀ a ∈ μ.support, f a = g a) : μ.map f = μ.map g :=
  μ.bind_congr_support fun a ha => by rw [h a ha]
theorem bind_comm (μ : Law α) (ν : Law β) (f : α → β → Law γ) :
    (μ.bind fun a => ν.bind fun b => f a b) = ν.bind fun b => μ.bind fun a => f a b := ext' fun _ => μ.ex_comm ν _

@[simp] theorem bind_eq.{u} {α β : Type u} (μ : Law α) (f : α → Law β) : μ >>= f = μ.bind f := rfl
@[simp] theorem pure_eq (a : α) : (pure a : Law α) = Law.pure a := rfl
@[simp] theorem map_eq.{u} {α β : Type u} (μ : Law α) (f : α → β) : f <$> μ = μ.map f := rfl
instance : LawfulMonad Law := LawfulMonad.mk' Law (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)

end Law


end
end

-- Shared.Probability.Events
section
/-! # Events: complements, the union bound and Markov's inequality -/

noncomputable section

namespace Law

variable {α β ι : Type*}

theorem pr_congr (μ : Law α) {E F : α → Prop} (h : ∀ a, E a ↔ F a) : μ.pr E = μ.pr F :=
  congrArg μ.pr (funext fun a => propext (h a))
@[simp] theorem pr_true (μ : Law α) : (μ.pr fun _ => True) = 1 := by simp [pr]
@[simp] theorem pr_false (μ : Law α) : (μ.pr fun _ => False) = 0 := by simp [pr]
theorem pr_mono_support (μ : Law α) {E F : α → Prop} (h : ∀ a ∈ μ.support, E a → F a) : μ.pr E ≤ μ.pr F :=
  μ.ex_mono_support fun a ha => by
    by_cases hE : E a
    · rw [if_pos hE, if_pos (h a ha hE)]
    · rw [if_neg hE]
      split_ifs <;> norm_num
theorem pr_congr_support (μ : Law α) {E F : α → Prop} (h : ∀ a ∈ μ.support, E a ↔ F a) : μ.pr E = μ.pr F :=
  le_antisymm (μ.pr_mono_support fun a ha => (h a ha).1) (μ.pr_mono_support fun a ha => (h a ha).2)
theorem pr_mono (μ : Law α) {E E' : α → Prop} (h : ∀ a, E a → E' a) : μ.pr E ≤ μ.pr E' :=
  μ.pr_mono_support fun a _ => h a
theorem pr_nonneg (μ : Law α) (E : α → Prop) : 0 ≤ μ.pr E := μ.pr_false ▸ μ.pr_mono fun _ => False.elim
theorem pr_le_one (μ : Law α) (E : α → Prop) : μ.pr E ≤ 1 := μ.pr_true ▸ μ.pr_mono fun _ _ => trivial
theorem mass_le_one (μ : Law α) (a : α) : μ.mass a ≤ 1 := μ.pr_le_one _
theorem mass_le_pr (μ : Law α) {E : α → Prop} {a : α} (h : E a) : μ.mass a ≤ μ.pr E := μ.pr_mono fun _ e => e ▸ h


theorem pr_and_add_pr_and_not (μ : Law α) (E F : α → Prop) :
    ((μ.pr fun a => E a ∧ F a) + μ.pr fun a => E a ∧ ¬F a) = μ.pr E := by
  simp only [pr, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> by_cases h' : F a <;> simp [h, h']
theorem pr_or_add_pr_and (μ : Law α) (E F : α → Prop) :
    ((μ.pr fun a => E a ∨ F a) + μ.pr fun a => E a ∧ F a) = μ.pr E + μ.pr F := by
  simp only [pr, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> by_cases h' : F a <;> simp [h, h']
theorem pr_not (μ : Law α) (E : α → Prop) : (μ.pr fun a => ¬E a) = 1 - μ.pr E := by
  have h := μ.pr_and_add_pr_and_not (fun _ => True) E
  simp only [true_and, pr_true] at h
  exact eq_sub_of_add_eq' h
theorem pr_or_le (μ : Law α) (E E' : α → Prop) : (μ.pr fun a => E a ∨ E' a) ≤ μ.pr E + μ.pr E' :=
  μ.pr_or_add_pr_and E E' ▸ le_add_of_nonneg_right (μ.pr_nonneg _)
/-- An event that implies one of two others. -/
theorem pr_le_add (μ : Law α) {E F G : α → Prop} (h : ∀ a, E a → F a ∨ G a) : μ.pr E ≤ μ.pr F + μ.pr G :=
  (μ.pr_mono h).trans (μ.pr_or_le F G)
theorem le_pr_and (μ : Law α) (E F : α → Prop) : μ.pr E + μ.pr F - 1 ≤ μ.pr fun a => E a ∧ F a := by
  linarith [μ.pr_or_add_pr_and E F, μ.pr_le_one fun a => E a ∨ F a]

theorem pr_eq_zero_iff {μ : Law α} {E : α → Prop} : μ.pr E = 0 ↔ ∀ a ∈ μ.support, ¬E a :=
  ⟨fun h _ ha hE => ((mass_pos ha).trans_le (μ.mass_le_pr hE)).ne' h,
    fun h => le_antisymm ((μ.pr_mono_support h).trans_eq μ.pr_false) (μ.pr_nonneg E)⟩
theorem pr_eq_one_iff {μ : Law α} {E : α → Prop} : μ.pr E = 1 ↔ ∀ a ∈ μ.support, E a := by
  rw [eq_comm, ← sub_eq_zero, ← pr_not, pr_eq_zero_iff]
  simp only [not_not]
theorem pr_pos_iff {μ : Law α} {E : α → Prop} : 0 < μ.pr E ↔ ∃ a ∈ μ.support, E a := by
  refine ⟨fun h => ?_, fun ⟨a, ha, hE⟩ => (mass_pos ha).trans_le (μ.mass_le_pr hE)⟩
  by_contra none
  exact h.ne' (pr_eq_zero_iff.2 fun a ha hE => none ⟨a, ha, hE⟩)
theorem pr_eq_zero (μ : Law α) {E : α → Prop} (h : ∀ a, ¬E a) : μ.pr E = 0 := pr_eq_zero_iff.2 fun a _ => h a
theorem pr_eq_one (μ : Law α) {E : α → Prop} (h : ∀ a, E a) : μ.pr E = 1 := pr_eq_one_iff.2 fun a _ => h a
theorem pr_or_of_disjoint (μ : Law α) {E F : α → Prop} (h : ∀ a, E a → ¬F a) :
    (μ.pr fun a => E a ∨ F a) = μ.pr E + μ.pr F := by
  rw [← pr_or_add_pr_and, μ.pr_eq_zero (E := fun a => E a ∧ F a) fun a e => h a e.1 e.2, add_zero]
/-- The probabilistic method. -/
theorem exists_of_pr_pos (μ : Law α) {E : α → Prop} (h : 0 < μ.pr E) : ∃ a, E a := (pr_pos_iff.1 h).imp fun _ h => h.2
theorem exists_of_pr_lt (μ : Law α) {E F : α → Prop} (h : μ.pr F < μ.pr E) : ∃ a ∈ μ.support, E a ∧ ¬F a := by
  by_contra none
  exact not_le.2 h (μ.pr_mono_support fun a ha hE => not_not.1 fun hF => none ⟨a, ha, hE, hF⟩)
theorem exists_not_of_pr_lt_one (μ : Law α) {E : α → Prop} (h : μ.pr E < 1) : ∃ a ∈ μ.support, ¬E a :=
  pr_pos_iff.1 (μ.pr_not E ▸ sub_pos.2 h)

@[simp] theorem mem_support_map {μ : Law α} {f : α → β} {b : β} : b ∈ (μ.map f).support ↔ ∃ a ∈ μ.support, f a = b := by
  rw [mem_support_iff_pos, mass_map, pr_pos_iff]
@[simp] theorem mem_support_bind {μ : Law α} {f : α → Law β} {b : β} :
    b ∈ (μ.bind f).support ↔ ∃ a ∈ μ.support, b ∈ (f a).support := by
  simp only [mem_support (a := b), mass_bind, ne_eq, μ.ex_eq_zero_iff fun a => (f a).mass_nonneg b, not_forall,
    exists_prop]
@[simp] theorem support_pure (a : α) : (Law.pure a).support = {a} := by
  classical
  ext b
  simp [mem_support, mass_pure, @eq_comm _ a]

/-! ## Sums -/

theorem pr_eq_sum_support (μ : Law α) (E : α → Prop) [DecidablePred E] : μ.pr E = ∑ a ∈ μ.support.filter E, μ.mass a := by
  simp only [pr_eq, ex_eq_sum_support, Finset.sum_filter, mul_ite, mul_one, mul_zero]
theorem pr_eq_sum [Fintype α] (μ : Law α) (E : α → Prop) [DecidablePred E] :
    μ.pr E = ∑ a ∈ Finset.univ.filter E, μ.mass a := by
  simp only [pr_eq, ex_eq_sum_mass, Finset.sum_filter, mul_ite, mul_one, mul_zero]
theorem pr_mem (μ : Law α) (s : Finset α) : μ.pr (· ∈ s) = ∑ a ∈ s, μ.mass a := by
  classical
  simp only [mass, pr_eq, ← ex_sum, Finset.sum_ite_eq]
/-- An event, split according to the value of a statistic. -/
theorem pr_eq_sum_fiber [Fintype β] (μ : Law α) (E : α → Prop) (X : α → β) :
    μ.pr E = ∑ b, μ.pr fun a => X a = b ∧ E a := by
  classical
  simp only [pr_eq, ← ex_sum]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
theorem ex_ite (μ : Law α) (E : α → Prop) [DecidablePred E] (x y : ℝ) :
    (μ.ex fun a => if E a then x else y) = μ.pr E * x + (1 - μ.pr E) * y := by
  rw [← pr_not, pr_eq, pr_eq, ← ex_mul_const, ← ex_mul_const, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
/-- The expected number of events that happen. -/
theorem ex_card_filter (μ : Law α) (s : Finset ι) (E : ι → α → Prop) [∀ i a, Decidable (E i a)] :
    (μ.ex fun a => ((s.filter fun i => E i a).card : ℝ)) = ∑ i ∈ s, μ.pr (E i) := by
  simp only [pr_eq, ← ex_sum, Finset.sum_boole]

/-! ## Markov's inequality and the union bound -/

theorem pr_le_ex (μ : Law α) {E : α → Prop} {φ : α → ℝ} (h0 : ∀ a, 0 ≤ φ a) (h1 : ∀ a, E a → 1 ≤ φ a) :
    μ.pr E ≤ μ.ex φ :=
  μ.ex_mono fun a => by split_ifs with h; exacts [h1 a h, h0 a]
/-- Markov's inequality. -/
theorem pr_ge_le (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) {c : ℝ} (hc : 0 < c) :
    (μ.pr fun a => c ≤ φ a) ≤ μ.ex φ / c :=
  μ.ex_div_const φ c ▸ μ.pr_le_ex (fun a => div_nonneg (h a) hc.le) fun _ ha => (one_le_div hc).2 ha
theorem pr_gt_le (μ : Law α) {φ : α → ℝ} (h : ∀ a, 0 ≤ φ a) {c : ℝ} (hc : 0 < c) :
    (μ.pr fun a => c < φ a) ≤ μ.ex φ / c :=
  (μ.pr_mono fun _ => le_of_lt).trans (μ.pr_ge_le h hc)
/-- A variable that is at most 1, and at most `c` outside a bad event. -/
theorem ex_le_add_pr (μ : Law α) {φ : α → ℝ} {bad : α → Prop} {c : ℝ} (nonneg : 0 ≤ c)
    (one : ∀ a, φ a ≤ 1) (h : ∀ a, ¬bad a → φ a ≤ c) : μ.ex φ ≤ c + μ.pr bad := by
  rw [pr, ← μ.ex_const c, ← ex_add]
  exact μ.ex_mono fun a => by split_ifs with hb; exacts [by linarith [one a], by linarith [h a hb]]
/-- Markov's inequality from above: a variable bounded by `M` is often not far below its mean. -/
theorem ex_sub_le_mul_pr_gt (μ : Law α) {φ : α → ℝ} {M : ℝ} (h : ∀ a, φ a ≤ M) (c : ℝ) :
    μ.ex φ - c ≤ (M - c) * μ.pr fun a => c < φ a := by
  classical
  have := μ.ex_mono (φ := φ) (ψ := fun a => if c < φ a then M else c) fun a => by
    split_ifs with hc; exacts [h a, not_lt.1 hc]
  rw [ex_ite] at this
  linarith
/-- The union bound. -/
theorem pr_exists_mem_le (μ : Law α) (s : Finset ι) (E : ι → α → Prop) :
    (μ.pr fun a => ∃ i ∈ s, E i a) ≤ ∑ i ∈ s, μ.pr (E i) := by
  classical
  rw [← ex_card_filter]
  exact μ.pr_le_ex (fun _ => Nat.cast_nonneg _) fun a ⟨i, hi, h⟩ =>
    Nat.one_le_cast.2 (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, h⟩⟩)
theorem pr_exists_mem_le_card_mul (μ : Law α) (s : Finset ι) {E : ι → α → Prop} {p : ℝ} (h : ∀ i ∈ s, μ.pr (E i) ≤ p) :
    (μ.pr fun a => ∃ i ∈ s, E i a) ≤ s.card * p :=
  (μ.pr_exists_mem_le s E).trans ((Finset.sum_le_card_nsmul _ _ p h).trans_eq (nsmul_eq_mul _ _))
theorem pr_exists_le [Fintype ι] (μ : Law α) (E : ι → α → Prop) : (μ.pr fun a => ∃ i, E i a) ≤ ∑ i, μ.pr (E i) := by
  simpa using μ.pr_exists_mem_le Finset.univ E
theorem pr_exists_le_card_mul_const [Fintype ι] (μ : Law α) {E : ι → α → Prop} {p : ℝ} (h : ∀ i, μ.pr (E i) ≤ p) :
    (μ.pr fun a => ∃ i, E i a) ≤ Fintype.card ι * p := by
  simpa using μ.pr_exists_mem_le_card_mul Finset.univ fun i _ => h i
/-- If the probabilities of some events sum to less than one, some outcome avoids them all. -/
theorem exists_forall_not [Fintype ι] (μ : Law α) {E : ι → α → Prop} (h : ∑ i, μ.pr (E i) < 1) : ∃ ω, ∀ i, ¬E i ω :=
  (μ.exists_not_of_pr_lt_one ((μ.pr_exists_le E).trans_lt h)).imp fun _ h => not_exists.1 h.2

end Law


end
end

-- Shared.Probability.Product
section
/-! # Independent samples -/

noncomputable section

namespace Law

variable {α β γ δ ι κ : Type*}

/-! ## Pairs -/

theorem ex_prod (μ : Law α) (ν : Law β) (φ : α × β → ℝ) :
    (μ.prod ν).ex φ = μ.ex fun a => ν.ex fun b => φ (a, b) := rfl
theorem ex_prod' (μ : Law α) (ν : Law β) (φ : α × β → ℝ) :
    (μ.prod ν).ex φ = ν.ex fun b => μ.ex fun a => φ (a, b) := μ.ex_comm ν fun a b => φ (a, b)
theorem pr_prod (μ : Law α) (ν : Law β) (E : α × β → Prop) :
    (μ.prod ν).pr E = μ.ex fun a => ν.pr fun b => E (a, b) := rfl
theorem pr_prod' (μ : Law α) (ν : Law β) (E : α × β → Prop) :
    (μ.prod ν).pr E = ν.ex fun b => μ.pr fun a => E (a, b) := μ.ex_prod' ν _
theorem ex_prod_mul (μ : Law α) (ν : Law β) (f : α → ℝ) (g : β → ℝ) :
    ((μ.prod ν).ex fun w => f w.1 * g w.2) = μ.ex f * ν.ex g := by
  simp only [ex_prod, ex_const_mul, ex_mul_const]
theorem pr_prod_and (μ : Law α) (ν : Law β) (E : α → Prop) (F : β → Prop) :
    ((μ.prod ν).pr fun w => E w.1 ∧ F w.2) = μ.pr E * ν.pr F := by
  simp only [pr, ← ex_prod_mul]
  exact ex_congr _ fun w => by by_cases h : E w.1 <;> by_cases h' : F w.2 <;> simp [h, h']
theorem mass_prod (μ : Law α) (ν : Law β) (w : α × β) : (μ.prod ν).mass w = μ.mass w.1 * ν.mass w.2 :=
  (pr_congr _ fun _ => Prod.ext_iff).trans (μ.pr_prod_and ν (· = w.1) (· = w.2))
@[simp] theorem mem_support_prod {μ : Law α} {ν : Law β} {w : α × β} :
    w ∈ (μ.prod ν).support ↔ w.1 ∈ μ.support ∧ w.2 ∈ ν.support := by
  simp only [mem_support, mass_prod, mul_ne_zero_iff]
@[simp] theorem prod_map_fst (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.fst = μ :=
  ext' fun φ => by simp only [ex_map, ex_prod, ex_const]
@[simp] theorem prod_map_snd (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.snd = ν :=
  ext' fun φ => by simp only [ex_map, ex_prod, ex_const]
theorem prod_map_swap (μ : Law α) (ν : Law β) : (μ.prod ν).map Prod.swap = ν.prod μ := ext' fun _ => μ.ex_prod' ν _
theorem map_prod_map (μ : Law α) (ν : Law β) (f : α → γ) (g : β → δ) :
    (μ.map f).prod (ν.map g) = (μ.prod ν).map fun w => (f w.1, g w.2) := rfl
theorem prod_bind (μ : Law α) (ν : Law β) (f : α × β → Law γ) :
    (μ.prod ν).bind f = μ.bind fun a => ν.bind fun b => f (a, b) := rfl
theorem bind_prod_left (ρ : Law γ) (μ : γ → Law α) (ν : Law β) :
    (ρ.bind fun ξ => (μ ξ).prod ν) = (ρ.bind μ).prod ν := rfl
theorem bind_prod_right (ρ : Law γ) (μ : Law α) (ν : γ → Law β) :
    (ρ.bind fun ξ => μ.prod (ν ξ)) = μ.prod (ρ.bind ν) := ρ.bind_comm μ _

/-! ## Families -/

variable {A B : ι → Type*}

theorem mass_pi [Fintype ι] (μ : ∀ i, Law (A i)) (x : ∀ i, A i) : (pi μ).mass x = ∏ i, (μ i).mass (x i) := by
  classical
  have e : Fintype.ofFinite ι = ‹Fintype ι› := Subsingleton.elim _ _
  rw [pi, mass_ofFinset, e]
  split_ifs with h
  · rfl
  · obtain ⟨i, hi⟩ := not_forall.1 (mt Fintype.mem_piFinset.2 h)
    exact (Finset.prod_eq_zero (f := fun i => (μ i).mass (x i)) (Finset.mem_univ i) (mass_eq_zero hi)).symm
@[simp] theorem mem_support_pi [Finite ι] {μ : ∀ i, Law (A i)} {x : ∀ i, A i} :
    x ∈ (pi μ).support ↔ ∀ i, x i ∈ (μ i).support := by
  have := Fintype.ofFinite ι
  simp only [mem_support, mass_pi, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
/-- For functions of different coordinates, the mean of the product is the product of the means. -/
theorem ex_pi_prod [Fintype ι] (μ : ∀ i, Law (A i)) (φ : ∀ i, A i → ℝ) :
    ((pi μ).ex fun x => ∏ i, φ i (x i)) = ∏ i, (μ i).ex (φ i) := by
  classical
  rw [ex_eq_sum_of_subset _ (s := Fintype.piFinset fun i => (μ i).support)
    fun x hx => Fintype.mem_piFinset.2 (mem_support_pi.1 hx)]
  simp only [ex_eq_sum_support, Finset.prod_univ_sum, mass_pi, Finset.prod_mul_distrib]
theorem ex_pi_prod_finset [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    ((pi μ).ex fun x => ∏ i ∈ S, φ i (x i)) = ∏ i ∈ S, (μ i).ex (φ i) := by
  classical
  have := Fintype.ofFinite ι
  have all (f : ι → ℝ) : ∏ i ∈ S, f i = ∏ i, if i ∈ S then f i else 1 := by simp
  simp only [all]
  rw [ex_pi_prod μ fun i a => if i ∈ S then φ i a else 1]
  exact Finset.prod_congr rfl fun i _ => by by_cases h : i ∈ S <;> simp [h]
theorem pr_pi_forall_mem [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (E : ∀ i, A i → Prop) :
    ((pi μ).pr fun x => ∀ i ∈ S, E i (x i)) = ∏ i ∈ S, (μ i).pr (E i) := by
  classical
  simp only [pr_eq, ← ex_pi_prod_finset, Finset.prod_boole]
theorem pr_pi_forall [Fintype ι] (μ : ∀ i, Law (A i)) (E : ∀ i, A i → Prop) :
    ((pi μ).pr fun x => ∀ i, E i (x i)) = ∏ i, (μ i).pr (E i) := by
  simpa using pr_pi_forall_mem μ Finset.univ E
theorem pr_iid_forall [Fintype ι] (μ : Law α) (E : α → Prop) :
    ((μ.iid ι).pr fun x => ∀ i, E (x i)) = μ.pr E ^ Fintype.card ι := by
  simpa using pr_pi_forall (fun _ : ι => μ) fun _ => E
theorem ex_pi_apply [Finite ι] (μ : ∀ i, Law (A i)) (i : ι) (φ : A i → ℝ) :
    ((pi μ).ex fun x => φ (x i)) = (μ i).ex φ := by
  classical
  simpa using ex_pi_prod_finset μ {i} (Function.update (fun _ _ => 0) i φ)
theorem pr_pi_apply [Finite ι] (μ : ∀ i, Law (A i)) (i : ι) (E : A i → Prop) :
    ((pi μ).pr fun x => E (x i)) = (μ i).pr E := open Classical in ex_pi_apply μ i fun a => if E a then 1 else 0
@[simp] theorem pi_map_apply [Finite ι] (μ : ∀ i, Law (A i)) (i : ι) : ((pi μ).map fun x => x i) = μ i :=
  ext' (ex_pi_apply μ i)
theorem ex_pi_sum [Finite ι] (μ : ∀ i, Law (A i)) (S : Finset ι) (φ : ∀ i, A i → ℝ) :
    ((pi μ).ex fun x => ∑ i ∈ S, φ i (x i)) = ∑ i ∈ S, (μ i).ex (φ i) :=
  (ex_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => ex_pi_apply μ i (φ i))
/-- Independent two-step experiments may be run one step at a time. -/
theorem pi_bind [Finite ι] (μ : ∀ i, Law (A i)) (f : ∀ i, A i → Law (B i)) :
    (pi fun i => (μ i).bind (f i)) = (pi μ).bind fun x => pi fun i => f i (x i) := by
  have := Fintype.ofFinite ι
  refine ext_mass fun y => ?_
  simp only [mass_pi, mass_bind]
  exact (ex_pi_prod μ fun i a => (f i a).mass (y i)).symm
@[simp] theorem pi_pure [Finite ι] (x : ∀ i, A i) : (pi fun i => Law.pure (x i)) = Law.pure x :=
  ext' fun φ => (ex_congr_support _ fun y hy => congrArg φ (funext (by simpa using hy))).trans (ex_const _ (φ x))
theorem pi_map [Finite ι] (μ : ∀ i, Law (A i)) (f : ∀ i, A i → B i) :
    (pi fun i => (μ i).map (f i)) = (pi μ).map fun x i => f i (x i) := by
  simp only [map, pi_bind, pi_pure]
/-- Distinct coordinates of an independent family are independent. -/
theorem pi_map_comp [Finite ι] [Finite κ] (μ : ∀ i, Law (A i)) {e : κ → ι} (he : Function.Injective e) :
    ((pi μ).map fun x k => x (e k)) = pi fun k => μ (e k) := by
  classical
  have := Fintype.ofFinite κ
  refine ext_mass fun y => ?_
  have one (k : κ) (a : A (e k)) : (∀ j, e j = e k → HEq a (y j)) ↔ a = y k := by simp [he.eq_iff]
  have h := pr_pi_forall_mem μ (Finset.univ.map ⟨e, he⟩) fun i a => ∀ j, e j = i → HEq a (y j)
  rw [Finset.prod_map] at h
  rw [mass_pi, mass_map]
  refine ((pr_congr _ fun x => ?_).trans h).trans (Finset.prod_congr rfl fun k _ => pr_congr _ (one k))
  refine ⟨fun hx i hi => ?_, fun hx => funext fun k => (one k _).1 (hx (e k) (by simp))⟩
  obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hi
  exact (one k _).2 (congrFun hx k)
/-- A family of independent pairs is a pair of independent families. -/
theorem pi_prod [Finite ι] (μ : ∀ i, Law (A i)) (ν : ∀ i, Law (B i)) :
    (pi fun i => (μ i).prod (ν i)) = ((pi μ).prod (pi ν)).map fun w i => (w.1 i, w.2 i) := by
  simp only [prod, pi_bind, pi_map, bind_map, map_map]
/-- Drawing some of the coordinates afresh leaves the law unchanged. -/
theorem pi_resample [Finite ι] (μ : ∀ i, Law (A i)) (P : ι → Prop) [DecidablePred P] :
    ((pi μ).bind fun x => (pi μ).map fun y i => if P i then y i else x i) = pi μ := by
  have h := pi_bind μ fun i a => (μ i).map fun b => if P i then b else a
  simp only [pi_map] at h
  exact h.symm.trans (congrArg pi (funext fun i => by by_cases hi : P i <;> simp [hi]))
theorem pi_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) (ν : Law (A i)) :
    pi (Function.update μ i ν) = (pi μ).bind fun x => ν.map (Function.update x i) := by
  have step (x : ∀ j, A j) : ν.map (Function.update x i) =
      pi fun j => (Function.update μ i ν j).map fun b => if j = i then b else x j := by
    rw [pi_map]
    conv_lhs => rw [← Function.update_self i ν μ, ← pi_map_apply (Function.update μ i ν) i, map_map]
    exact Law.map_congr _ fun y => funext fun j => by by_cases h : j = i <;> [(subst h; simp); simp [h]]
  simp only [step]
  rw [← pi_bind μ fun j a => (Function.update μ i ν j).map fun b => if j = i then b else a]
  exact congrArg pi (funext fun j => by by_cases h : j = i <;> simp [h])
theorem pi_resample_one [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) :
    ((pi μ).bind fun x => (μ i).map (Function.update x i)) = pi μ := by rw [← pi_update, Function.update_eq_self]
theorem ex_pi_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) (φ : (∀ i, A i) → ℝ) :
    (pi μ).ex φ = (pi μ).ex fun x => (μ i).ex fun a => φ (Function.update x i a) :=
  congrArg (·.ex φ) (pi_resample_one μ i).symm
theorem pr_pi_update [Finite ι] [DecidableEq ι] (μ : ∀ i, Law (A i)) (i : ι) (E : (∀ i, A i) → Prop) :
    (pi μ).pr E = (pi μ).ex fun x => (μ i).pr fun a => E (Function.update x i a) := ex_pi_update μ i _
theorem pi_of_isEmpty [Finite ι] [IsEmpty ι] (μ : ∀ i, Law (A i)) (x : ∀ i, A i) : pi μ = Law.pure x :=
  Subsingleton.elim _ _
/-- Two laws correspond under a bijection if their masses do. -/
theorem eq_map_of_mass_equiv (e : α ≃ β) {μ : Law α} {ν : Law β} (h : ∀ a, ν.mass (e a) = μ.mass a) : ν = μ.map e :=
  ext_mass fun b => by
    obtain ⟨a, rfl⟩ := e.surjective b
    rw [mass_map_of_injective _ e.injective, h]
/-- Draw the first coordinate, and then the others. -/
theorem pi_finCons {n : ℕ} {A : Fin (n + 1) → Type*} (μ : ∀ i, Law (A i)) :
    pi μ = (μ 0).bind fun a => (pi fun i : Fin n => μ i.succ).map (Fin.cons a) :=
  eq_map_of_mass_equiv (Fin.consEquiv A) (μ := (μ 0).prod (pi fun i : Fin n => μ i.succ)) fun w => by
    rw [mass_prod, mass_pi, mass_pi, Fin.prod_univ_succ]
    rfl
/-- Draw the last coordinate after the others. -/
theorem pi_finSnoc {n : ℕ} {A : Fin (n + 1) → Type*} (μ : ∀ i, Law (A i)) :
    pi μ = (pi fun i : Fin n => μ i.castSucc).bind fun x => (μ (Fin.last n)).map (Fin.snoc x) :=
  (eq_map_of_mass_equiv (Fin.snocEquiv A) (μ := (μ (Fin.last n)).prod (pi fun i : Fin n => μ i.castSucc)) fun w => by
    rw [mass_prod, mass_pi, mass_pi, Fin.prod_univ_castSucc, mul_comm]
    simp [Fin.snocEquiv]).trans (bind_comm (μ (Fin.last n)) _ fun a x => Law.pure (Fin.snoc x a))
theorem pi_sumElim [Finite ι] [Finite κ] (μ : ι ⊕ κ → Law α) :
    pi μ = (pi fun i => μ (.inl i)).bind fun x => (pi fun k => μ (.inr k)).map (Sum.elim x) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine eq_map_of_mass_equiv (Equiv.sumArrowEquivProdArrow ι κ α).symm
    (μ := (pi fun i => μ (.inl i)).prod (pi fun k => μ (.inr k))) fun w => ?_
  rw [mass_prod, mass_pi, mass_pi, mass_pi, Fintype.prod_sum_type]
  rfl
/-- A table of independent entries may be drawn row by row. -/
theorem pi_uncurry [Finite ι] [Finite κ] (μ : ι × κ → Law α) :
    pi μ = (pi fun i => pi fun k => μ (i, k)).map fun x p => x p.1 p.2 := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  refine eq_map_of_mass_equiv (Equiv.curry ι κ α).symm fun x => ?_
  simp only [mass_pi, Fintype.prod_prod_type]
  rfl

end Law


end
end

-- Shared.Probability.Conditioning
section
/-! # Conditioning and reweighting -/

noncomputable section

namespace Law

variable {α β ι : Type*} {μ : Law α} {E F : α → Prop}

theorem ex_cond [DecidablePred E] (h : 0 < μ.pr E) (φ : α → ℝ) :
    (μ.cond E).ex φ = (μ.ex fun a => if E a then φ a else 0) / μ.pr E := by
  rw [Law.cond, dif_pos h, ex_ofFinset, μ.ex_eq_sum_support, Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
theorem cond_of_pr_eq_zero (h : μ.pr E = 0) : μ.cond E = μ := by rw [Law.cond, dif_neg (not_lt.2 h.le)]
theorem pr_mul_ex_cond (μ : Law α) (E : α → Prop) [DecidablePred E] (φ : α → ℝ) :
    μ.pr E * (μ.cond E).ex φ = μ.ex fun a => if E a then φ a else 0 := by
  rcases (μ.pr_nonneg E).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact ((μ.ex_congr_support fun a ha => if_neg (pr_eq_zero_iff.1 h.symm a ha)).trans (μ.ex_const 0)).symm
  · rw [ex_cond h, mul_div_cancel₀ _ h.ne']
theorem pr_mul_pr_cond (μ : Law α) (E F : α → Prop) : μ.pr E * (μ.cond E).pr F = μ.pr fun a => E a ∧ F a := by
  classical
  rw [(μ.cond E).pr_eq, pr_mul_ex_cond, pr_eq]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
theorem pr_cond (h : 0 < μ.pr E) (F : α → Prop) : (μ.cond E).pr F = (μ.pr fun a => E a ∧ F a) / μ.pr E := by
  rw [← pr_mul_pr_cond, mul_div_cancel_left₀ _ h.ne']
theorem pr_cond_le (h : 0 < μ.pr E) (F : α → Prop) : (μ.cond E).pr F ≤ μ.pr F / μ.pr E :=
  (pr_cond h F).trans_le (div_le_div_of_nonneg_right (μ.pr_mono fun _ h => h.2) h.le)
theorem pr_cond_self (h : 0 < μ.pr E) : (μ.cond E).pr E = 1 := by simp only [pr_cond h, and_self, div_self h.ne']
theorem mass_cond [DecidablePred E] (h : 0 < μ.pr E) (a : α) :
    (μ.cond E).mass a = if E a then μ.mass a / μ.pr E else 0 := by
  rw [mass, pr_cond h]
  split_ifs with ha
  · exact congrArg (· / _) (μ.pr_congr fun b => ⟨fun e => e.2, fun e => ⟨e ▸ ha, e⟩⟩)
  · rw [μ.pr_eq_zero fun b (e : E b ∧ b = a) => ha (e.2 ▸ e.1), zero_div]
theorem mem_support_cond (h : 0 < μ.pr E) {a : α} : a ∈ (μ.cond E).support ↔ a ∈ μ.support ∧ E a := by
  classical
  by_cases ha : E a <;> simp [mem_support, mass_cond h, ha, h.ne']
theorem support_cond_subset (μ : Law α) (E : α → Prop) : (μ.cond E).support ⊆ μ.support := by
  rcases (μ.pr_nonneg E).eq_or_lt with h | h
  · rw [cond_of_pr_eq_zero h.symm]
  · exact fun a ha => ((mem_support_cond h).1 ha).1
theorem cond_eq_self (h : ∀ a ∈ μ.support, E a) : μ.cond E = μ := ext_pr fun a => by
  rw [← one_mul (pr _ _), ← pr_eq_one_iff.2 h, pr_mul_pr_cond]
  exact μ.pr_congr_support fun b hb => and_iff_right (h b hb)
@[simp] protected theorem cond_true (μ : Law α) : (μ.cond fun _ => True) = μ := cond_eq_self fun _ _ => trivial
theorem cond_cond (h : 0 < μ.pr fun a => E a ∧ F a) : (μ.cond E).cond F = μ.cond fun a => E a ∧ F a := by
  have hE : 0 < μ.pr E := h.trans_le (μ.pr_mono fun _ h => h.1)
  have hF : 0 < (μ.cond E).pr F := (pr_cond hE F).symm ▸ div_pos h hE
  refine ext_pr fun a => ?_
  rw [pr_cond hF, pr_cond hE, pr_cond hE, pr_cond h, div_div_div_cancel_right₀ hE.ne']
  simp only [and_assoc]
theorem cond_map (μ : Law α) (f : α → β) (G : β → Prop) : (μ.map f).cond G = (μ.cond fun a => G (f a)).map f := by
  rcases (μ.pr_nonneg fun a => G (f a)).eq_or_lt with h | h
  · rw [cond_of_pr_eq_zero h.symm, cond_of_pr_eq_zero (μ := μ.map f) h.symm]
  · exact ext_pr fun b => (pr_cond (μ := μ.map f) h _).trans (pr_cond h (f · = b)).symm
theorem pr_fiber_pos (X : α → β) {a : α} (h : a ∈ μ.support) : 0 < μ.pr (X · = X a) := pr_pos_iff.2 ⟨a, h, rfl⟩

/-- The law of total expectation, for an event and its complement. -/
theorem ex_eq_cond_add_cond (μ : Law α) (E : α → Prop) (φ : α → ℝ) :
    μ.ex φ = μ.pr E * (μ.cond E).ex φ + (1 - μ.pr E) * (μ.cond fun a => ¬E a).ex φ := by
  classical
  rw [← pr_not, pr_mul_ex_cond, pr_mul_ex_cond, ← ex_add]
  exact μ.ex_congr fun a => by by_cases h : E a <;> simp [h]
/-- The law of total expectation: draw `X` first, and then the outcome given `X`. -/
theorem ex_ex_cond (μ : Law α) (X : α → β) (φ : β → α → ℝ) :
    ((μ.map X).ex fun x => (μ.cond (X · = x)).ex (φ x)) = μ.ex fun a => φ (X a) a := by
  classical
  rw [(μ.map X).ex_eq_sum_support]
  simp only [mass_map, pr_mul_ex_cond, ← ex_sum]
  exact μ.ex_congr_support fun a ha => by rw [Finset.sum_ite_eq, if_pos (mem_support_map.2 ⟨a, ha, rfl⟩)]
theorem map_bind_cond (μ : Law α) (X : α → β) : ((μ.map X).bind fun x => μ.cond (X · = x)) = μ :=
  ext' fun φ => μ.ex_ex_cond X fun _ => φ

/-- Independent samples stay independent when each is conditioned separately. -/
theorem prod_cond {ν : Law β} {G : β → Prop} (hE : 0 < μ.pr E) (hG : 0 < ν.pr G) :
    ((μ.prod ν).cond fun w => E w.1 ∧ G w.2) = (μ.cond E).prod (ν.cond G) := by
  classical
  refine ext_mass fun w => ?_
  rw [mass_cond ((mul_pos hE hG).trans_eq (pr_prod_and ..).symm), pr_prod_and, mass_prod, mass_prod, mass_cond hE,
    mass_cond hG]
  by_cases h : E w.1 <;> by_cases h' : G w.2 <;> simp [h, h', div_mul_div_comm]
theorem pi_cond [Finite ι] {A : ι → Type*} {μ : ∀ i, Law (A i)} {E : ∀ i, A i → Prop} (h : ∀ i, 0 < (μ i).pr (E i)) :
    ((pi μ).cond fun x => ∀ i, E i (x i)) = pi fun i => (μ i).cond (E i) := by
  have := Fintype.ofFinite ι
  refine ext_mass fun x => ?_
  rw [mass_pi, mass, pr_cond ((Finset.prod_pos fun i _ => h i).trans_eq (pr_pi_forall μ E).symm), pr_pi_forall]
  simp only [mass, pr_cond (h _), Finset.prod_div_distrib, ← pr_pi_forall, forall_and, funext_iff]

/-- The law whose density with respect to `μ` is `f`. -/
def tilt (μ : Law α) (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a) (h1 : μ.ex f = 1) : Law α :=
  ofFinset μ.support (fun a => μ.mass a * f a) (fun a _ => mul_nonneg (μ.mass_nonneg a) (h0 a))
    ((μ.ex_eq_sum_support f).symm.trans h1)
@[simp] theorem ex_tilt (μ : Law α) (f : α → ℝ) (h0 h1) (φ : α → ℝ) :
    (μ.tilt f h0 h1).ex φ = μ.ex fun a => f a * φ a := by
  simp only [tilt, ex_ofFinset, μ.ex_eq_sum_support, mul_assoc]
theorem mass_tilt (μ : Law α) (f : α → ℝ) (h0 h1) (a : α) : (μ.tilt f h0 h1).mass a = μ.mass a * f a := by
  simp only [mass, pr, ex_tilt, ← ex_mul_const]
  exact μ.ex_congr fun b => by by_cases h : b = a <;> simp [h]

end Law


end
end

-- Shared.Probability.Uniform
section
/-! # Uniform laws: counting, changing the coins, products and additive maps -/

noncomputable section

variable {α β γ Ω Ω' Ξ ι : Type*}

/-! ## Counting -/

theorem ex_unifOn (s : Finset α) (h : s.Nonempty) (φ : α → ℝ) : (unifOn s h).ex φ = (∑ a ∈ s, φ a) / s.card := by
  rw [unifOn, Law.ex_ofFinset, ← Finset.mul_sum, inv_mul_eq_div]
theorem pr_unifOn (s : Finset α) (h : s.Nonempty) (E : α → Prop) [DecidablePred E] :
    (unifOn s h).pr E = (s.filter E).card / s.card := by rw [Law.pr_eq, ex_unifOn, Finset.sum_boole]
theorem mass_unifOn [DecidableEq α] (s : Finset α) (h : s.Nonempty) (a : α) :
    (unifOn s h).mass a = if a ∈ s then 1 / (s.card : ℝ) else 0 := by rw [unifOn, Law.mass_ofFinset, one_div]
@[simp] theorem support_unifOn (s : Finset α) (h : s.Nonempty) : (unifOn s h).support = s := by
  classical
  ext a
  simp [Law.mem_support, mass_unifOn, h.ne_empty]
theorem unif_eq_unifOn (Ω : Type*) [Fintype Ω] [Nonempty Ω] : unif Ω = unifOn Finset.univ Finset.univ_nonempty := by
  rw [unif]
  exact congrArg (fun i : Fintype Ω => unifOn (@Finset.univ Ω i) (@Finset.univ_nonempty Ω i _))
    (Subsingleton.elim (Fintype.ofFinite Ω) _)

theorem ex_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] (φ : Ω → ℝ) : (unif Ω).ex φ = (∑ ω, φ ω) / Fintype.card Ω := by
  rw [unif_eq_unifOn, ex_unifOn, Finset.card_univ]
theorem sum_eq_card_mul_ex_unif [Fintype Ω] [Nonempty Ω] (φ : Ω → ℝ) : ∑ ω, φ ω = Fintype.card Ω * (unif Ω).ex φ := by
  rw [ex_unif, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
theorem pr_unif (Ω : Type*) [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] :
    (unif Ω).pr E = (Finset.univ.filter E).card / Fintype.card Ω := by rw [unif_eq_unifOn, pr_unifOn, Finset.card_univ]
theorem pr_unif_mem [Fintype Ω] [Nonempty Ω] (s : Finset Ω) : (unif Ω).pr (· ∈ s) = s.card / Fintype.card Ω := by
  classical
  rw [pr_unif, show Finset.univ.filter (· ∈ s) = s by ext; simp]
theorem mass_unif [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).mass a = 1 / Fintype.card Ω := by
  classical
  rw [unif_eq_unifOn, mass_unifOn, if_pos (Finset.mem_univ a), Finset.card_univ]
theorem pr_unif_eq [Fintype Ω] [Nonempty Ω] (a : Ω) : (unif Ω).pr (· = a) = 1 / Fintype.card Ω := mass_unif a
theorem unifOn_cond (s : Finset α) (hs : s.Nonempty) (E : α → Prop) [DecidablePred E] (h : (s.filter E).Nonempty) :
    (unifOn s hs).cond E = unifOn (s.filter E) h := by
  classical
  have pos : 0 < (unifOn s hs).pr E := Law.pr_pos_iff.2 (h.imp fun a ha => by simpa using ha)
  refine Law.ext' fun φ => ?_
  rw [Law.ex_cond pos, pr_unifOn, ex_unifOn, ex_unifOn, Finset.sum_filter,
    div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 hs).ne')]
theorem unif_cond [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) [DecidablePred E] (h : (Finset.univ.filter E).Nonempty) :
    (unif Ω).cond E = unifOn (Finset.univ.filter E) h := by rw [unif_eq_unifOn, unifOn_cond _ _ _ h]
theorem law_eq_unifOn_of_injective [Fintype Ω] [Nonempty Ω] {X : Ω → α} (inj : Function.Injective X) {s : Finset α}
    (h : s.Nonempty) (range : ∀ a, a ∈ s ↔ ∃ ω, X ω = a) : law X = unifOn s h := by
  obtain rfl : s = Finset.univ.map ⟨X, inj⟩ := by ext; simp [range]
  exact Law.ext' fun φ => by rw [law, Law.ex_map, ex_unif, ex_unifOn, Finset.sum_map, Finset.card_map]; rfl

section Uniform
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] [Finite Ξ] [Nonempty Ξ]

theorem mass_unif' (a : Ω) : (unif Ω).mass a = 1 / Nat.card Ω := by
  have := Fintype.ofFinite Ω
  rw [mass_unif, Nat.card_eq_fintype_card]
theorem pr_unif' (E : Ω → Prop) : (unif Ω).pr E = Nat.card {ω // E ω} / Nat.card Ω := by
  classical
  have := Fintype.ofFinite Ω
  rw [pr_unif, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
@[simp] theorem mem_support_unif (a : Ω) : a ∈ (unif Ω).support := by
  have := Fintype.ofFinite Ω
  simp [unif_eq_unifOn]
theorem pr_unif_pos {E : Ω → Prop} (h : ∃ ω, E ω) : 0 < (unif Ω).pr E := by simpa [Law.pr_pos_iff] using h
/-- A law with equal masses is uniform. -/
theorem Law.eq_unif_of_mass_eq {μ : Law Ω} (h : ∀ a b, μ.mass a = μ.mass b) : μ = unif Ω := by
  have := Fintype.ofFinite Ω
  refine Law.ext_mass fun a => ?_
  rw [mass_unif, ← μ.sum_mass, ← ex_unif, Law.ex_congr _ fun b => h b a, Law.ex_const]
/-- Conditioning a uniform law on an event gives a uniform point of the event. -/
theorem unif_cond_eq_law (E : Ω → Prop) [Nonempty {ω // E ω}] : (unif Ω).cond E = law (Subtype.val : {ω // E ω} → Ω) := by
  classical
  have := Fintype.ofFinite Ω
  have h : (Finset.univ.filter E).Nonempty := ‹Nonempty {ω // E ω}›.elim fun ω => ⟨ω, by simp [ω.2]⟩
  rw [unif_cond E h, law_eq_unifOn_of_injective Subtype.val_injective h (by simp)]

/-! ## Functions of uniform coins -/

@[simp] theorem ex_law (X : Ω → α) (φ : α → ℝ) : (law X).ex φ = (unif Ω).ex fun ω => φ (X ω) := rfl
@[simp] theorem mem_support_law {X : Ω → α} {a : α} : a ∈ (law X).support ↔ ∃ ω, X ω = a := by
  simp only [law, Law.mem_support_map, mem_support_unif, true_and]
@[simp] theorem pr_law (X : Ω → α) (E : α → Prop) : (law X).pr E = (unif Ω).pr fun ω => E (X ω) :=
  rfl
@[simp] theorem law_id : (law fun ω : Ω => ω) = unif Ω := rfl
@[simp] theorem unif_map (X : Ω → α) : (unif Ω).map X = law X := rfl
@[simp] theorem law_map (X : Ω → α) (f : α → β) : (law X).map f = law fun ω => f (X ω) := rfl
@[simp] theorem law_bind (X : Ω → α) (f : α → Law β) : (law X).bind f = (unif Ω).bind fun ω => f (X ω) := rfl
@[simp] theorem law_const (a : α) : (law fun _ : Ω => a) = Law.pure a :=
  (unif Ω).map_const a
theorem law_congr {X Y : Ω → α} (h : ∀ ω, X ω = Y ω) : law X = law Y :=
  congrArg law (funext h)

/-- A uniform value equals a fixed guess with probability one over the number of values. -/
theorem pr_eq_of_unif {A : Type*} [Fintype A] [Nonempty A] {Y : Ω → A} (h : law Y = unif A) (a : A) :
    ((unif Ω).pr fun ω => Y ω = a) = 1 / Fintype.card A :=
  (congrArg (·.pr (· = a)) h).trans (pr_unif_eq a)

/-- Changing the coins: a bijection sends uniform coins to uniform coins. -/
theorem law_bijective {e : Ω → Ω'} (h : Function.Bijective e) : law e = unif Ω' := by
  refine (Law.eq_map_of_mass_equiv (Equiv.ofBijective e h) fun ω => ?_).symm
  rw [mass_unif', mass_unif', Nat.card_congr (Equiv.ofBijective e h)]
theorem law_equiv (e : Ω' ≃ Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) (law_bijective e.bijective)
theorem law_comp {e : Ω' → Ω} (h : law e = unif Ω) (X : Ω → α) : (law fun ω => X (e ω)) = law X :=
  congrArg (·.map X) h
/-- Applying the same function to two variables with equal laws gives equal laws. -/
theorem law_comp_congr {X : Ω → α} {Y : Ω' → α} (h : law X = law Y) (f : α → β) :
    (law fun ω => f (X ω)) = law fun ω => f (Y ω) :=
  congrArg (·.map f) h
theorem unif_prod_unif : (unif Ξ).prod (unif Ω) = unif (Ξ × Ω) :=
  Law.ext_mass fun w => by simp only [Law.mass_prod, mass_unif', Nat.card_prod, Nat.cast_mul, one_div, mul_inv]
theorem law_prod (X : Ξ × Ω → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ξ, ω) :=
  congrArg (·.map X) unif_prod_unif.symm
theorem law_prod' (X : Ω × Ξ → α) : law X = (unif Ξ).bind fun ξ => law fun ω => X (ω, ξ) :=
  (law_equiv (Equiv.prodComm Ξ Ω) X).symm.trans (law_prod _)

/-- Swapping the first two of three coins leaves the law unchanged. -/
theorem law_left_comm (X : Ω × Ξ × Ω' → α) : law X = law fun p : Ξ × Ω × Ω' => X (p.2.1, p.1, p.2.2) :=
  (law_equiv ⟨_, fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩ X).symm
theorem law_right_comm (X : (Ω × Ξ) × Ω' → α) : law X = law fun p : (Ω × Ω') × Ξ => X ((p.1.1, p.2), p.1.2) :=
  (law_equiv ⟨_, fun p => ((p.1.1, p.2), p.1.2), fun _ => rfl, fun _ => rfl⟩ X).symm
theorem unif_prod : unif (Ξ × Ω) = (unif Ξ).bind fun ξ => (unif Ω).map fun ω => (ξ, ω) := law_prod fun p => p
theorem law_pair (X : Ω → α) (Y : Ω' → β) : (law fun p : Ω × Ω' => (X p.1, Y p.2)) = (law X).prod (law Y) :=
  law_prod _
/-- With `n + 1` coins, one may draw the first coin and then the remaining `n`. -/
theorem law_finCons {n : ℕ} (X : (Fin (n + 1) → Ω) → α) :
    law X = (unif Ω).bind fun a => law fun ρ => X (Fin.cons a ρ) :=
  (law_equiv (Fin.consEquiv fun _ => Ω) X).symm.trans (law_prod _)

/-- The mean over a pair of independent coins is an iterated mean. -/
theorem ex_unif_pair (φ : Ξ × Ω → ℝ) :
    (unif (Ξ × Ω)).ex φ = (unif Ξ).ex fun ξ => (unif Ω).ex fun ω => φ (ξ, ω) := by
  rw [unif_prod]
  rfl

theorem pr_unif_prod (E : Ξ × Ω → Prop) :
    (unif (Ξ × Ω)).pr E = (unif Ξ).ex fun ξ => (unif Ω).pr fun ω => E (ξ, ω) :=
  ex_unif_pair _
theorem law_prod_congr {X : Ξ × Ω → α} {Y : Ξ × Ω' → α} (h : ∀ ξ, (law fun ω => X (ξ, ω)) = law fun ω => Y (ξ, ω)) :
    law X = law Y := by
  rw [law_prod X, law_prod Y, funext h]

/-- If the law of `X` is `μ` for every fixed first part of the coins, then the law of `X` is `μ`. -/
theorem law_prod_const {X : Ξ × Ω → α} {μ : Law α} (h : ∀ ξ, (law fun ω => X (ξ, ω)) = μ) : law X = μ := by
  simp only [law_prod X, h, Law.bind_const]

theorem law_comp_fst {e : Ξ → Ω' → Ω} (h : ∀ ξ, law (e ξ) = unif Ω) (X : Ω × Ξ → α) :
    (law fun p : Ω' × Ξ => X (e p.2 p.1, p.2)) = law X := by
  rw [law_prod', law_prod' X]
  exact Law.bind_congr _ fun ξ => law_comp (h ξ) fun ω => X (ω, ξ)

theorem law_comp_snd {e : Ξ → Ω' → Ω} (h : ∀ ξ, law (e ξ) = unif Ω) (X : Ξ × Ω → α) :
    (law fun p : Ξ × Ω' => X (p.1, e p.1 p.2)) = law X :=
  law_prod_congr (Y := X) fun ξ => law_comp (h ξ) fun ω => X (ξ, ω)
@[simp] theorem law_fst (X : Ω → α) : (law fun p : Ω × Ξ => X p.1) = law X :=
  (law_prod' fun p : Ω × Ξ => X p.1).trans ((unif Ξ).bind_const (law X))
@[simp] theorem law_snd (X : Ω → α) : (law fun p : Ξ × Ω => X p.2) = law X :=
  (law_prod fun p : Ξ × Ω => X p.2).trans ((unif Ξ).bind_const (law X))
theorem pr_unif_fst (E : Ω → Prop) : ((unif (Ω × Ξ)).pr fun p => E p.1) = (unif Ω).pr E :=
  congrArg (·.pr E) (law_fst fun ω => ω)
theorem pr_unif_snd (E : Ω → Prop) : ((unif (Ξ × Ω)).pr fun p => E p.2) = (unif Ω).pr E :=
  congrArg (·.pr E) (law_snd fun ω => ω)
/-- For a bijection onto a product, the first component is uniformly distributed. -/
theorem law_fst_of_bijective {e : Ξ → Ω × Ω'} (h : Function.Bijective e) : (law fun ξ => (e ξ).1) = unif Ω :=
  (law_comp (law_bijective h) Prod.fst).trans (law_fst fun ω => ω)
/-- The pair `(X, Y)` is uniform when `X` is uniform and `Y` is uniform for each fixing of the coins of `X`. -/
theorem law_pair_unif [Finite α] [Nonempty α] [Finite β] [Nonempty β] {X : Ξ → α} {Y : Ξ → Ω → β}
    (hX : law X = unif α) (hY : ∀ ξ, law (Y ξ) = unif β) : (law fun p : Ξ × Ω => (X p.1, Y p.1 p.2)) = unif (α × β) :=
  calc (law fun p : Ξ × Ω => (X p.1, Y p.1 p.2))
      = law fun p : Ξ × β => (X p.1, p.2) := law_prod_congr fun ξ => law_comp (hY ξ) fun b => (X ξ, b)
    _ = (unif β).bind fun b => law fun a : α => (a, b) :=
      (law_prod' _).trans (congrArg _ (funext fun b => law_comp hX fun a => (a, b)))
    _ = unif (α × β) := (law_prod' fun p : α × β => p).symm
/-- One-time pad: a constant plus a uniform group element is uniform. -/
theorem law_add_left [AddGroup Ω] (c : Ω) : (law fun ω : Ω => c + ω) = unif Ω :=
  law_bijective (Equiv.addLeft c).bijective
theorem law_add_right [AddGroup Ω] (c : Ω) : (law fun ω : Ω => ω + c) = unif Ω :=
  law_bijective (Equiv.addRight c).bijective
theorem law_of_surjective [AddGroup Ω] [AddGroup Ω'] (f : Ω →+ Ω') (h : Function.Surjective f) : law f = unif Ω' := by
  have shift : ∀ y, (law fun ω => f ω + y) = law f := fun y => by
    obtain ⟨c, rfl⟩ := h y
    exact (law_congr fun ω => (map_add f ω c).symm).trans (law_comp (law_add_right c) f)
  calc law f = (unif Ω').bind fun y => law fun ω => f ω + y := by simp only [shift, Law.bind_const]
    _ = law fun p : Ω × Ω' => f p.1 + p.2 := (law_prod' fun p : Ω × Ω' => f p.1 + p.2).symm
    _ = unif Ω' := by simp only [law_prod fun p : Ω × Ω' => f p.1 + p.2, law_add_left, Law.bind_const]
/-- Two additive maps whose ranges agree have equal laws. -/
theorem law_eq_of_range_eq [AddGroup Ω] [AddGroup Ω'] [AddGroup α] (f : Ω →+ α) (g : Ω' →+ α) (h : f.range = g.range) :
    law f = law g := by
  have : Finite g.range := Finite.of_surjective _ g.rangeRestrict_surjective
  have hf : Function.Surjective (f.codRestrict g.range fun ω => h ▸ ⟨ω, rfl⟩) := fun ⟨y, hy⟩ => by
    obtain ⟨ω, rfl⟩ : y ∈ f.range := h ▸ hy
    exact ⟨ω, rfl⟩
  exact law_comp_congr ((law_of_surjective _ hf).trans (law_of_surjective _ g.rangeRestrict_surjective).symm)
    Subtype.val
/-- If `X` and `Y` on the same coins have the same law, they differ by a permutation of the coins. -/
theorem exists_perm_of_law_eq {X Y : Ω → β} (h : law X = law Y) : ∃ e : Equiv.Perm Ω, ∀ ω, Y (e ω) = X ω := by
  classical
  have := Fintype.ofFinite Ω
  have card (b : β) : Fintype.card {ω // X ω = b} = Fintype.card {ω // Y ω = b} := by
    have e := congrArg (Law.pr · (· = b)) h
    simp only [pr_law, pr_unif] at e
    rw [div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at e
    simpa only [Fintype.card_subtype] using e
  exact ⟨Equiv.ofFiberEquiv fun b => Fintype.equivOfCardEq (card b), Equiv.ofFiberEquiv_map _⟩
theorem ex_unif_comp {e : Ω' → Ω} (h : law e = unif Ω) (φ : Ω → ℝ) : ((unif Ω').ex fun ω => φ (e ω)) = (unif Ω).ex φ :=
  congrArg (·.ex φ) h
theorem pr_unif_comp {e : Ω' → Ω} (h : law e = unif Ω) (E : Ω → Prop) : ((unif Ω').pr fun ω => E (e ω)) = (unif Ω).pr E :=
  congrArg (·.pr E) h
theorem ex_unif_equiv (e : Ω' ≃ Ω) (φ : Ω → ℝ) : ((unif Ω').ex fun ω => φ (e ω)) = (unif Ω).ex φ :=
  ex_unif_comp (law_bijective e.bijective) φ
theorem pr_unif_equiv (e : Ω' ≃ Ω) (E : Ω → Prop) : ((unif Ω').pr fun ω => E (e ω)) = (unif Ω).pr E :=
  pr_unif_comp (law_bijective e.bijective) E
theorem law_mul_left [Group Ω] (c : Ω) : (law fun ω : Ω => c * ω) = unif Ω := law_bijective (Equiv.mulLeft c).bijective
theorem law_mul_right [Group Ω] (c : Ω) : (law fun ω : Ω => ω * c) = unif Ω := law_bijective (Equiv.mulRight c).bijective
theorem law_inv [Group Ω] : (law fun ω : Ω => ω⁻¹) = unif Ω := law_bijective inv_involutive.bijective
/-- A variable is uniform if, for any two values, some permutation of the coins turns one into the other. -/
theorem law_eq_unif_of_symm {X : Ω → Ω'} (h : ∀ a b, ∃ e : Ω ≃ Ω, ∀ ω, X (e ω) = a ↔ X ω = b) : law X = unif Ω' :=
  Law.eq_unif_of_mass_eq fun a b => (h a b).elim fun e he => (pr_unif_equiv e (X · = a)).symm.trans (Law.pr_congr _ he)
end Uniform

/-! ## Uniform families -/

/-- A uniform family has independent uniform coordinates. -/
theorem unif_pi [Finite ι] (Ω : ι → Type*) [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] :
    unif (∀ i, Ω i) = Law.pi fun i => unif (Ω i) := by
  classical
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite (Ω i)
  exact Law.ext_mass fun x => by
    simp only [Law.mass_pi, mass_unif, Fintype.card_pi, Nat.cast_prod, Finset.prod_div_distrib, Finset.prod_const_one]
theorem unif_fun (ι Ω : Type*) [Finite ι] [Finite Ω] [Nonempty Ω] : unif (ι → Ω) = (unif Ω).iid ι := unif_pi _
theorem law_pi_eq_pi [Finite ι] {Ω A : ι → Type*} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (X : ∀ i, Ω i → A i) :
    (law fun (ω : ∀ i, Ω i) i => X i (ω i)) = Law.pi fun i => law (X i) := by
  simp only [law, Law.pi_map, unif_pi Ω]
theorem ex_unif_prod [Fintype ι] {Ω : ι → Type*} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] (φ : ∀ i, Ω i → ℝ) :
    ((unif (∀ i, Ω i)).ex fun ω => ∏ i, φ i (ω i)) = ∏ i, (unif (Ω i)).ex (φ i) := by rw [unif_pi, Law.ex_pi_prod]
theorem pr_unif_forall [Fintype ι] [Finite Ω] [Nonempty Ω] (E : Ω → Prop) :
    ((unif (ι → Ω)).pr fun ω => ∀ i, E (ω i)) = (unif Ω).pr E ^ Fintype.card ι := by rw [unif_fun, Law.pr_iid_forall]
theorem ex_unif_bool (φ : Bool → ℝ) : (unif Bool).ex φ = (φ false + φ true) / 2 := by simp [ex_unif, add_comm]
theorem ex_unif_F2 (φ : ZMod 2 → ℝ) : (unif (ZMod 2)).ex φ = (φ 0 + φ 1) / 2 := by
  rw [ex_unif, ZMod.card, show ∑ b, φ b = φ 0 + φ 1 from Fin.sum_univ_two φ, Nat.cast_ofNat]

end
end

-- DepthHierarchy.Switching.Guessing
section
/-!
# Nobody can find a disguised row (Lemma 14.4, Steps 2 and 5)

Suppose that each filled uncolored row could equally well be any of `M` rows that look the same to the DNF. Then the `k` literals
of a term hit it with probability at most `k / M`, and the decoder rarely succeeds. But a long path lets the decoder succeed whenever
the patterns are right. So long paths are rare.
-/
namespace DepthHierarchy.Switching
open ProofSystems Complexity Classical
variable {V W Table Ω : Type} {M k h : ℕ}

/-- The probability that a random function has prescribed values on `U`. -/
theorem pr_agree [Finite Table] [NeZero M] (U : Finset Table) (u₀ : Table → Fin M) :
    (unif (Table → Fin M)).pr (fun u => ∀ X ∈ U, u X = u₀ X) = (1 / M) ^ U.card := by
  rw [unif_pi, Law.pr_pi_forall_mem _ U fun X m => m = u₀ X]
  simp only [pr_unif_eq, Fintype.card_fin, Finset.prod_const]

namespace Layout
variable {τ : CNF V} {F : DNF W}

/-- `ρ u` is a projection in which the uncolored row of each table `X` has the place `u X` among `M` rows. Its place is disguised
from the variable `w` if `w` is a fixed constant, or lies in one of those rows and shows the pattern `κ X` when its row is a decoy. -/
def Disguised (L : Layout τ W Table) (ρ : (Table → Fin M) → Projection W V) (κ : Table → Fin 10) (w : W) : Prop :=
  (∃ c, ∀ u, ρ u w = .const c) ∨
    ∃ m l, ∀ u, ρ u w = if u (L.home w) = m then .lit l else .const (L.bit w (κ (L.home w)))

variable {L : Layout τ W Table}

section
variable {ρ : (Table → Fin M) → Projection W V} {κ : Table → Fin 10} {w : W}

/-- What the decoder sees depends only on the rows that it has found. -/
theorem Disguised.fill_eq (disguised : L.Disguised ρ κ w) {U : Finset Table} {u u₀} (agree : ∀ X ∈ U, u X = u₀ X) :
    L.fill (ρ u) κ U w = L.fill (ρ u₀) κ U w := by
  rcases disguised with ⟨c, hc⟩ | ⟨m, l, hm⟩
  · simp only [fill, hc]
  · by_cases found : L.home w ∈ U
    · simp only [fill, hm, agree _ found]
    · by_cases here : u (L.home w) = m <;> by_cases here₀ : u₀ (L.home w) = m <;> simp [fill, hm, here, here₀, found]

/-- A variable lies in the uncolored row for only one of its places. -/
theorem Disguised.one_place [NeZero M] (disguised : L.Disguised ρ κ w) : ∃ m, ∀ u x, ρ u w = .lit x → u (L.home w) = m := by
  rcases disguised with ⟨c, hc⟩ | ⟨m, l, hm⟩
  · exact ⟨0, fun u x image => by simp [hc] at image⟩
  · exact ⟨m, fun u x image => by_contra fun elsewhere => by simp [hm, elsewhere] at image⟩

/-- Each step of the decoder is an answer 0, an answer 1 or a hit, and a hit has probability at most `k / M`. -/
theorem pr_finds_le [Finite Table] [NeZero M] (narrow : F.WidthAtMost k) (disguised : ∀ t ∈ F, ∀ l ∈ t, L.Disguised ρ κ l.1)
    (n g : ℕ) (U : Finset Table) (π : Set (Literal V)) (u₀ : Table → Fin M) :
    (unif (Table → Fin M)).pr (fun u => (∀ X ∈ U, u X = u₀ X) ∧ L.Finds (ρ u) κ F n g U π) ≤
      (1 / M) ^ U.card * (3 ^ n * (k / M) ^ g) := by
  have nothing (n : ℕ) (U : Finset Table) (π) (u₀ : Table → Fin M) :
      (unif (Table → Fin M)).pr (fun u => (∀ X ∈ U, u X = u₀ X) ∧ L.Finds (ρ u) κ F n 0 U π) ≤
        (1 / M) ^ U.card * (3 ^ n * (k / M) ^ 0) := by
    refine ((Law.pr_mono _ fun _ h => h.1).trans (pr_agree U u₀).le).trans (le_mul_of_one_le_right (by positivity) ?_)
    rw [pow_zero, mul_one]
    exact one_le_pow₀ (by norm_num)
  induction n generalizing g U π u₀ with
  | zero =>
    rcases g with _ | g
    · exact nothing _ _ _ _
    · exact (Law.pr_eq_zero _ fun _ h => Nat.succ_ne_zero g h.2).le.trans (by positivity)
  | succ n ih =>
    rcases g with _ | g
    · exact nothing _ _ _ _
    -- The rows found so far determine the first compatible term, and the next query.
    have same_first (u) (agree : ∀ X ∈ U, u X = u₀ X) :
        firstTerm τ (L.fill (ρ u) κ U) F π = firstTerm τ (L.fill (ρ u₀) κ U) F π :=
      firstTerm_congr fun t ht l hl => (disguised t ht l hl).fill_eq agree
    rcases first : firstTerm τ (L.fill (ρ u₀) κ U) F π with _ | t
    · refine (Law.pr_eq_zero _ ?_).le.trans (by positivity)
      rintro u ⟨agree, t, ht, -⟩
      simp [same_first u agree, first] at ht
    have disguised := disguised t (firstTerm_mem first)
    let Hit (l : Literal W) (u : Table → Fin M) := (∀ X ∈ U, u X = u₀ X) ∧ L.home l.1 ∉ U ∧ (∃ x, ρ u l.1 = .lit x) ∧
      L.Finds (ρ u) κ F n g (insert (L.home l.1) U) π
    let Answer (b : Bool) (u : Table → Fin M) := (∀ X ∈ U, u X = u₀ X) ∧
      L.Finds (ρ u) κ F n (g + 1) U ((nextQuery (L.fill (ρ u₀) κ U) π t).elim π fun y => insert (y, b) π)
    have hit : ∀ l ∈ t.toFinset, (unif (Table → Fin M)).pr (Hit l) ≤ (1 / M) ^ (U.card + 1) * (3 ^ n * (k / M) ^ g) := by
      intro l hl
      by_cases found : L.home l.1 ∈ U
      · exact (Law.pr_eq_zero _ fun _ h => h.2.1 found).le.trans (by positivity)
      obtain ⟨m, place⟩ := (disguised l (List.mem_toFinset.1 hl)).one_place
      rw [← Finset.card_insert_of_notMem found]
      refine (Law.pr_mono _ ?_).trans (ih g _ π fun X => if X ∈ U then u₀ X else m)
      rintro u ⟨agree, -, ⟨x, image⟩, finds⟩
      refine ⟨fun X hX => ?_, finds⟩
      rcases Finset.mem_insert.1 hX with rfl | hX
      · rw [if_neg found, place u x image]
      · rw [if_pos hX, agree X hX]
    have width : (t.toFinset.card : ℝ) ≤ k := Nat.cast_le.2 (t.toFinset_card_le.trans (narrow t (firstTerm_mem first)))
    calc _ ≤ (unif _).pr (fun u => ∃ l ∈ t.toFinset, Hit l u) + (unif _).pr (fun u => ∃ b, Answer b u) := by
          refine Law.pr_le_add _ ?_
          rintro u ⟨agree, t', ht', step⟩
          obtain rfl : t = t' := by simpa [same_first u agree, first] using ht'
          rcases step with ⟨X, hX, new, finds⟩ | ⟨y, b, query, finds⟩
          · obtain ⟨l, hl, image, rfl⟩ := mem_met.1 hX
            exact .inl ⟨l, List.mem_toFinset.2 hl, agree, new, image, finds⟩
          · rw [nextQuery_congr fun l hl => (disguised l hl).fill_eq agree] at query
            exact .inr ⟨b, agree, by rwa [query]⟩
      _ ≤ k * ((1 / M) ^ (U.card + 1) * (3 ^ n * (k / M) ^ g)) + Fintype.card Bool * ((1 / M) ^ U.card * (3 ^ n * (k / M) ^ (g + 1))) :=
          add_le_add ((Law.pr_exists_mem_le_card_mul _ _ hit).trans (mul_le_mul_of_nonneg_right width (by positivity)))
            (Law.pr_exists_le_card_mul_const _ fun b => ih _ _ _ _)
      _ = _ := by rw [Fintype.card_bool]; push_cast; ring

end

variable [Finite Table] [Finite Ω] [Nonempty Ω]

/-- The random projection `ρ` hides its uncolored rows from `F` among `M` decoys of any chosen patterns `κ`: there are symmetries of
the sample space that move these rows to any of `M` places, and disguise the place from every variable of `F`. -/
def Hides (L : Layout τ W Table) (ρ : Ω → Projection W V) (F : DNF W) (M : ℕ) : Prop :=
  ∀ κ, ∃ move : (Table → Fin M) → Ω ≃ Ω, ∀ ω, ∀ t ∈ F, ∀ l ∈ t, L.Disguised (fun u => ρ (move u ω)) κ l.1

variable {ρ : Ω → Projection W V}

/-- The decoder rarely succeeds. -/
theorem Hides.pr_finds_le [NeZero M] (hides : L.Hides ρ F M) (narrow : F.WidthAtMost k) (κ) (n g : ℕ) :
    (unif Ω).pr (fun ω => L.Finds (ρ ω) κ F n g ∅ ∅) ≤ 3 ^ n * (k / M) ^ g := by
  obtain ⟨move, disguised⟩ := hides κ
  calc _ = (unif (Table → Fin M)).ex fun u => (unif Ω).pr fun ω => L.Finds (ρ (move u ω)) κ F n g ∅ ∅ :=
        ((Law.ex_congr _ fun u => pr_unif_equiv (move u) fun ω => L.Finds (ρ ω) κ F n g ∅ ∅).trans (Law.ex_const _ _)).symm
    _ = (unif Ω).ex fun ω => (unif (Table → Fin M)).pr fun u => L.Finds (ρ (move u ω)) κ F n g ∅ ∅ := Law.ex_comm ..
    _ ≤ _ := Law.ex_le_const _ fun ω => by simpa using Layout.pr_finds_le narrow (disguised ω) n g ∅ ∅ 0

/-- If a path meets `g` tables, then the decoder succeeds for a fraction `10⁻ᵍ` of the patterns. -/
theorem Hides.pr_path_le [NeZero M] (hides : L.Hides ρ F M) (fits : ∀ ω, L.Fits (ρ ω)) (narrow : F.WidthAtMost k) (g : ℕ) :
    (unif Ω).pr (fun ω => ∃ ts, ts.length = h ∧ Path τ (ρ ω) F ∅ ts ∧ (L.met (ρ ω) ts.flatten).card = g) * (1 / 10) ^ g ≤
      3 ^ (h + g) * (k / M) ^ g := by
  calc _ ≤ (unif Ω).ex fun ω => (unif (Table → Fin 10)).pr fun κ => L.Finds (ρ ω) κ F (h + g) g ∅ ∅ := by
        rw [Law.pr, ← Law.ex_mul_const]
        refine Law.ex_mono _ fun ω => ?_
        split
        next long =>
          obtain ⟨ts, rfl, p, rfl⟩ := long
          obtain ⟨β, decodes⟩ := finds_of_path (fits ω) p ∅
          refine le_trans ?_ (Law.pr_mono (E := fun κ => ∀ X ∈ L.met (ρ ω) ts.flatten, κ X = β X) _ fun κ right =>
            decodes κ (fun X hX _ => right X hX) _ ∅ (by simp) (by simp))
          rw [pr_agree]
          simp
        next => exact (zero_mul _).le.trans (Law.pr_nonneg _ _)
    _ = (unif (Table → Fin 10)).ex fun κ => (unif Ω).pr fun ω => L.Finds (ρ ω) κ F (h + g) g ∅ ∅ := Law.ex_comm ..
    _ ≤ _ := Law.ex_le_const _ fun κ => hides.pr_finds_le narrow κ _ _

/-- **A narrow DNF from which the uncolored rows are hidden has a shallow canonical tree.** -/
theorem Hides.pr_deep_le (hides : L.Hides ρ F M) (fits : ∀ ω, L.Fits (ρ ω)) (narrow : F.WidthAtMost k) (hk : 1 ≤ k) (hh : 1 ≤ h)
    (hM : 2 ^ 14 * k ≤ M) : (unif Ω).pr (fun ω => Deep τ (ρ ω) F h) ≤ (1 / 2) ^ h := by
  have : NeZero M := ⟨by omega⟩
  have sparse : (k / M : ℝ) ≤ 1 / 2 ^ 14 := by
    have : (2 ^ 14 * k : ℝ) ≤ M := by exact_mod_cast hM
    rw [div_le_iff₀ (Nat.cast_pos.2 (by omega))]
    linarith
  let E (g : ℕ) (ω : Ω) := ∃ ts, ts.length = h ∧ Path τ (ρ ω) F ∅ ts ∧ (L.met (ρ ω) ts.flatten).card = g
  have each (g : ℕ) : (unif Ω).pr (E g) ≤ (1 / 2) ^ h * (1 / 2) ^ g := by
    by_cases many : h ≤ g * 3
    · refine le_of_mul_le_mul_right ((hides.pr_path_le fits narrow g).trans ?_) (by positivity)
      calc (3 ^ (h + g) * (k / M) ^ g : ℝ) ≤ 3 ^ (4 * g) * (1 / 2 ^ 14) ^ g := by
            gcongr 3 ^ ?_ * ?_ ^ g
            exacts [by norm_num, by omega]
        _ ≤ (1 / 2) ^ (4 * g) * (1 / 10) ^ g := by
            rw [pow_mul, pow_mul, ← mul_pow, ← mul_pow]
            exact pow_le_pow_left₀ (by positivity) (by norm_num) g
        _ ≤ _ := by
            rw [← pow_add]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity)
    · refine (Law.pr_eq_zero _ ?_).le.trans (by positivity)
      rintro ω ⟨ts, rfl, p, rfl⟩
      exact many (length_le_met (fits ω) p)
  have := Fintype.ofFinite Table
  calc _ ≤ (unif Ω).pr fun ω => ∃ g ∈ Finset.range (Fintype.card Table), E (g + 1) ω := by
        refine Law.pr_mono _ fun ω ⟨ts, length, p⟩ => ?_
        have := length_le_met (fits ω) p
        have := (L.met (ρ ω) ts.flatten).card_le_univ
        exact ⟨(L.met (ρ ω) ts.flatten).card - 1, Finset.mem_range.2 (by omega), ts, length, p, by omega⟩
    _ ≤ ∑ g ∈ Finset.range (Fintype.card Table), (1 / 2 : ℝ) ^ h * (1 / 2) ^ (g + 1) :=
        (Law.pr_exists_mem_le _ _ _).trans (Finset.sum_le_sum fun g _ => each (g + 1))
    _ ≤ _ := by
        simp only [pow_succ, ← Finset.mul_sum, ← Finset.sum_mul]
        exact mul_le_of_le_one_right (by positivity) (by linarith [sum_geometric_two_le (Fintype.card Table)])

end Layout
end DepthHierarchy.Switching
end

-- DepthHierarchy.Switching.RandomProjection
section
/-!
# The random projection (Section 12.2)

The tables are filled in a fixed way. The literals of `τ` go into the uncolored rows, and each decoy gets one color and constant
values that satisfy the clauses. Then every table except the root is shuffled, and the matchings are set accordingly. Whatever the
shuffle, nothing is left of the lifted formula but the clauses of `τ`.
-/
namespace DepthHierarchy.Switching
open ProofSystems Lift
variable {τ : ThreeCNF} {q M : ℕ} {V : Type}

/-! ## Filling the tables -/

/-- The ten triples of values (12.4). A table with one value column uses one coordinate. -/
def pattern (p : Fin 10) (j : Fin 3) : Bool := Nat.testBit [1, 1, 2, 2, 4, 4, 3, 5, 6, 7][p] j

theorem pattern_nonzero : ∀ p, ∃ j, pattern p j = true := by decide

theorem exists_pattern (x : Fin 3 → Bool) (nonzero : ∃ j, x j = true) : ∃ p, ∀ j, pattern p j = x j := by
  have all : ∀ a b c : Bool, a ∨ b ∨ c → ∃ p, pattern p 0 = a ∧ pattern p 1 = b ∧ pattern p 2 = c := by decide
  obtain ⟨p, h₀, h₁, h₂⟩ := all (x 0) (x 1) (x 2) (by simpa [Fin.exists_fin_succ] using nonzero)
  exact ⟨p, fun | 0 => h₀ | 1 => h₁ | 2 => h₂⟩

/-- Every coordinate is balanced, so it can be matched with the first one or with its negation. -/
theorem exists_twist (j : Fin 3) (sign : Bool) : ∃ f : Equiv.Perm (Fin 10), ∀ p, pattern (f p) j = (sign == pattern p 0) := by
  let having (j : Fin 3) (b : Bool) := (List.finRange 10).filter (pattern · j == b)
  let f (j : Fin 3) (sign : Bool) (p : Fin 10) := (having j (sign == pattern p 0)).getD ((having 0 (pattern p 0)).idxOf p) 0
  have works : ∀ j sign, (∀ p p', f j sign p = f j sign p' → p = p') ∧ ∀ p, pattern (f j sign p) j = (sign == pattern p 0) := by
    simp only [f, having]; decide +kernel
  exact ⟨.ofBijective (f j sign) (Finite.injective_iff_bijective.1 (works j sign).1), (works j sign).2⟩

/-- The contents of a row: `none` for the uncolored row, and otherwise a color, one of `M` copies, and a pattern. -/
abbrev Content (q M : ℕ) := Option (Fin q × Fin M × Fin 10)

def hasColor (x : Content q M) (w : Fin q) : Bool := x.any (·.1 = w)

/-- What a value column with the coordinate `j` and the literal `ℓ` holds in a row. -/
def entry (j : Fin 3) (ℓ : Literal V) : Content q M → Image V
  | none => .lit ℓ
  | some (_, _, p) => .const (pattern p j)

theorem exists_unshuffled : ∃ e : Fin (rows q M) ≃ Content q M, ∀ r w, hasColor (e r) w = decide (r.val ≠ 0 ∧ r.val % q = w.val) := by
  have pos (r : Fin (10 * M * q)) : 0 < q := Nat.pos_of_mul_pos_left r.pos
  have small (r : Fin (10 * M * q)) : r.val / q < 10 * M := (Nat.div_lt_iff_lt_mul (pos r)).2 r.2
  let e : Fin (rows q M) → Content q M := Fin.cases none fun r =>
    some (⟨(r + 1) % q, Nat.mod_lt _ (pos r)⟩, ⟨r / q / 10, by have := small r; omega⟩, ⟨r / q % 10, by omega⟩)
  have injective : Function.Injective e := by
    intro r s
    cases r using Fin.cases <;> cases s using Fin.cases <;> simp [e]
    rename_i r s
    intro color copy pattern
    have rem : r.val % q = s.val % q := Nat.ModEq.add_right_cancel' 1 color
    have quot : r.val / q = s.val / q := by omega
    exact Fin.ext (by rw [← Nat.div_add_mod r q, rem, quot, Nat.div_add_mod])
  refine ⟨.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2 ⟨injective, by simp [rows]; ring⟩), fun r w => ?_⟩
  change hasColor (e r) w = _
  cases r using Fin.cases <;> simp [e, hasColor, Fin.ext_iff]

/-- The order of the rows before the shuffle. It has the colors that the root clauses prescribe. -/
noncomputable def unshuffled : Fin (rows q M) ≃ Content q M := exists_unshuffled.choose

/-- How the first link of a chain matches the patterns. The later links match equal contents. -/
noncomputable def twist : Chain τ → Equiv.Perm (Fin 10)
  | .toVar _ => 1
  | .toClause c j => (exists_twist j (τ.lit c j).2).choose

theorem pattern_twist (c : τ.Clause) (j p) : pattern (twist (.toClause c j) p) j = ((τ.lit c j).2 == pattern p 0) :=
  (exists_twist j _).choose_spec p

def relabel (f : Equiv.Perm (Fin 10)) : Equiv.Perm (Content q M) := .optionCongr (.prodCongr (.refl _) (.prodCongr (.refl _) f))

@[simp] theorem relabel_none (f) : relabel f (none : Content q M) = none := rfl
@[simp] theorem relabel_some (f) (w : Fin q) (m : Fin M) (p) : relabel f (some (w, m, p)) = some (w, m, f p) := rfl

/-! ## Shuffling the rows -/

/-- A permutation for each table. That of the root table is ignored. -/
abbrev Shuffle (τ : ThreeCNF) (q M : ℕ) := Table τ q → Equiv.Perm (Content q M)

variable (γ : Shuffle τ q M)

/-- The contents of the rows of a table after the shuffle. -/
noncomputable def content : Table τ q → Fin (rows q M) ≃ Content q M
  | .root => unshuffled
  | X => unshuffled.trans (γ X)

/-- Along a chain, the rows with the same label are matched. -/
noncomputable def label (ch : Chain τ) (i : Fin (q + 1)) : Fin (rows q M) ≃ Content q M :=
  if i.val = 0 then (content γ ch.source).trans (relabel (twist ch)) else content γ (ch.table i)

/-- The partner of the row `r` in the `i`th matching of a chain. -/
noncomputable def mate (ch : Chain τ) (i : Fin q) (forward : Bool) (r : Fin (rows q M)) : Fin (rows q M) :=
  if forward then (label γ ch i.succ).symm (label γ ch i.castSucc r) else (label γ ch i.castSucc).symm (label γ ch i.succ r)

/-- **Definition 12.3.** For a uniformly random `γ`, this is the random projection from `lift q M τ` to `τ`. -/
noncomputable def projection : Projection (Var τ q (rows q M)) τ.Var
  | .color X r w => .const (hasColor (content γ X r) w)
  | .value y r => entry 0 (y, true) (content γ (.ofVar y) r)
  | .carried c j i r => entry j (τ.lit c j) (content γ ((Chain.toClause c j).table i.succ) r)
  | .matched ch i r s => .const (mate γ ch i true r = s)
  | .aux ch i forward r s => .const ((mate γ ch i forward r).val < s.val)

/-! ## What becomes of the clauses -/

theorem projection_partner (ch i forward r s) : projection γ (partner ch i forward r s) = .const (mate γ ch i forward r = s) := by
  cases forward
  · simp only [partner, projection, mate, Bool.false_eq_true, ite_false, ite_true, Equiv.symm_apply_eq,
      eq_comm (a := label γ ch i.succ r)]
  · rfl

theorem label_mate (ch i r) : label γ ch i.succ (mate γ ch i true r) = label γ ch i.castSucc r := by simp [mate]

/-- The colors of a row are determined by its label. -/
theorem projection_color (ch : Chain τ) (i r w) : projection γ (.color (ch.table i) r w) = .const (hasColor (label γ ch i r) w) := by
  rw [projection, label]
  split
  next first =>
    rw [Chain.table, if_pos first, Equiv.trans_apply]
    rcases content γ ch.source r with _ | ⟨_, _, _⟩ <;> rfl
  next => rfl

/-- So is its value. -/
theorem holds_mem_pull (c j i r b π) :
    holds c j i r b ∈ (projection γ).pull π ↔ (entry j (τ.lit c j) (label γ (.toClause c j) i r)).Is π b := by
  cases i using Fin.cases with
  | succ i => simp [holds, Projection.mem_pull, projection, label]
  | zero =>
    simp only [holds, Projection.mem_pull, Fin.cases_zero, projection, label, Fin.val_zero, ite_true, Equiv.trans_apply,
      Chain.source]
    rcases content γ (.ofVar (τ.lit c j).1) r with _ | ⟨w, m, p⟩
    · simp [entry, Image.Is]
    · simp only [relabel_some, entry, Image.Is, pattern_twist]
      cases (τ.lit c j).2 <;> cases b <;> simp

theorem negate_holds {K} (c : τ.Clause) (j) (i : Fin (q + 1)) (r : Fin K) (b) : negate (holds c j i r b) = holds c j i r (!b) := by
  cases i using Fin.cases <;> cases b <;> simp [holds]

/-- **Lemma 12.4.** Every outcome of the random projection preserves local consistency. -/
theorem projection_preserves : (projection γ).Preserves (lift q M τ).toCNF τ.toCNF := by
  intro π hπ
  have one (x : Image τ.Var) (b) (h : x.Is π b) (h' : x.Is π (!b)) : False := by
    rcases x with c | ⟨y, s⟩
    · exact absurd (h.symm.trans h') (by simp)
    · have := hπ.unique h h'
      cases s <;> cases b <;> cases this
  refine ⟨fun l => one _ _, fun C hC => ?_⟩
  obtain ⟨c, rfl⟩ := ThreeCNF.mem_toCNF.1 hC
  by_contra falsified
  have all (j) : negate (Lift.lit c j) ∈ (projection γ).pull π :=
    by_contra fun h => falsified ⟨_, (ThreeCNF.mem_clause (τ := lift q M τ)).2 ⟨j, rfl⟩, h⟩
  clear falsified hC
  cases c with
  | root r w =>
    have h : hasColor (unshuffled r) w = !decide (r.val ≠ 0 ∧ r.val % q = w.val) := all 0
    exact one (.const _) _ (exists_unshuffled.choose_spec r w) h
  | somePartner ch i forward r piece =>
    cases piece with
    | first => simpa [Lift.lit, split, Projection.mem_pull, projection, Image.Is] using all 0
    | last => exact absurd (mate γ ch i forward r).2 (of_decide_eq_false (all 0))
    | step s =>
      have h₀ : ¬(mate γ ch i forward r).val < s.val := of_decide_eq_false (all 0)
      have h₂ : (mate γ ch i forward r).val < s.val + 1 := of_decide_eq_true (all 2)
      have h₁ : (projection γ (partner ch i forward r s)).Is π false := all 1
      rw [projection_partner] at h₁
      exact of_decide_eq_false h₁ (Fin.ext (by omega))
  | onePartner ch i forward r s s' distinct =>
    have h₀ : (projection γ (partner ch i forward r s)).Is π true := all 0
    have h₁ : (projection γ (partner ch i forward r s')).Is π true := all 1
    rw [projection_partner] at h₀ h₁
    exact distinct ((of_decide_eq_true h₀).symm.trans (of_decide_eq_true h₁))
  | sameColor ch i r s w b =>
    have matched : mate γ ch i true r = s := of_decide_eq_true (all 0)
    have h₁ : (projection γ (.color (ch.table i.castSucc) r w)).Is π (!!b) := all 1
    have h₂ : (projection γ (.color (ch.table i.succ) s w)).Is π (!b) := all 2
    rw [projection_color] at h₁ h₂
    rw [← matched, label_mate] at h₂
    exact one _ _ h₂ h₁
  | sameValue c j i r s b =>
    have matched : mate γ (.toClause c j) i true r = s := of_decide_eq_true (all 0)
    have h₁ : negate (holds c j i.castSucc r (!b)) ∈ (projection γ).pull π := all 1
    have h₂ : negate (holds c j i.succ s b) ∈ (projection γ).pull π := all 2
    rw [negate_holds, holds_mem_pull] at h₁ h₂
    rw [← matched, label_mate] at h₂
    exact one _ _ h₂ h₁
  | row c r =>
    have h (j) : (entry j (τ.lit c j) (label γ (.toClause c j) (Fin.last q) r)).Is π false := by
      simpa only [Lift.lit, negate_holds, holds_mem_pull, Bool.not_true] using all j
    have same (j) : label γ (.toClause c j) (Fin.last q) r = content γ (.ofClause c) r := by
      cases q with
      | zero => exact Option.ext fun x => x.1.elim0
      | succ q => simp [label, Chain.table, Chain.target]
    simp only [same] at h
    generalize content γ (.ofClause c) r = x at h
    rcases x with _ | ⟨w, m, p⟩
    · obtain ⟨l, hl, open'⟩ := hπ.safe _ (τ.clause_mem c)
      obtain ⟨j, rfl⟩ := ThreeCNF.mem_clause.1 hl
      exact open' (by simpa [entry, Image.Is, negate] using h j)
    · obtain ⟨j, hj⟩ := pattern_nonzero p
      exact one (.const _) true hj (h j)

end DepthHierarchy.Switching
end

-- DepthHierarchy.Switching.MissingShare
section
/-!
# Without one share, the uncolored rows are hidden (Lemma 14.4, Step 1)

Share `i` consists of the `i`th color of every table and the `i`th matching of every chain. Without it every chain is cut, and the
tables fall into components with one main table each. In all the tables of one component, exchange the uncolored row with a decoy of
color `i`. The other colors and the other matchings stay as they were. So a DNF that misses share `i` cannot tell where the
uncolored rows are. The paper conditions on the other shares, where we use this symmetry.
-/
namespace DepthHierarchy.Switching
open ProofSystems Complexity Lift Classical
variable {τ : ThreeCNF} {q K M k h : ℕ}

/-- The share to which a variable belongs (Definition 12.2). The value variables belong to none. -/
def share : Var τ q K → Option (Fin q)
  | .color _ _ i | .matched _ i _ _ | .aux _ i _ _ _ => some i
  | .value .. | .carried .. => none

/-- The term `t` has no variable of share `i`. -/
def Misses (i : Fin q) (t : List (Literal (Var τ q K))) : Prop := ∀ l ∈ t, share l.1 ≠ some i

variable (i : Fin q)

/-! ## Cutting the chains -/

/-- The end of its chain to which table `t` stays connected when link `i` is cut, and how the patterns arrive from there. -/
noncomputable def side (ch : Chain τ) (t : Fin (q + 1)) : Table τ q × Equiv.Perm (Fin 10) :=
  if t.val ≤ i.val then (ch.source, twist ch) else (ch.target, 1)

/-- The same, for any table. -/
noncomputable def origin : Table τ q → Table τ q × Equiv.Perm (Fin 10)
  | .inner ch t => side i ch t
  | X => (X, 1)

theorem origin_source (ch : Chain τ) : origin i ch.source = (ch.source, 1) := by cases ch <;> rfl

theorem origin_table (ch : Chain τ) {t : Fin (q + 1)} (ht : t.val ≠ 0) : origin i (ch.table t) = side i ch t := by
  rw [Chain.table, if_neg ht]
  split
  · rw [side, if_neg (by omega)]
    cases ch <;> rfl
  · rfl

/-- The main table from which a value variable gets its value. -/
noncomputable def home : Var τ q K → Table τ q
  | .value y _ => .ofVar y
  | .carried c j t _ => (side i (.toClause c j) t.succ).1
  | _ => .root

/-- The literal that it holds if its row is uncolored. -/
def hidden : Var τ q K → Option (Literal τ.Var)
  | .value y _ => some (y, true)
  | .carried c j _ _ => some (τ.lit c j)
  | _ => none

/-- The constant that it holds if its row has the pattern `p` in that main table. -/
noncomputable def bit : Var τ q K → Fin 10 → Bool
  | .carried c j t _, p => pattern ((side i (.toClause c j) t.succ).2 p) j
  | _, p => pattern p 0

/-- A value variable copies the table of a variable, up to sign, or else a column of the table of a clause. -/
theorem home_cases {w : Var τ q K} {l} (hw : hidden w = some l) :
    (home i w = .ofVar l.1 ∧ ∀ p, bit i w p = (l.2 == pattern p 0)) ∨
      ∃ c j, home i w = .ofClause c ∧ l = τ.lit c j ∧ ∀ p, bit i w p = pattern p j := by
  cases w <;> cases hw
  case value y r => exact .inl ⟨rfl, by simp [bit]⟩
  case carried c j t r =>
    simp only [home, bit, side]
    split
    · exact .inl ⟨rfl, pattern_twist c j⟩
    · exact .inr ⟨c, j, rfl, rfl, fun _ => rfl⟩

noncomputable def layout : Layout τ.toCNF (Var τ q K) (Table τ q) where
  home := home i
  hidden := hidden
  bit := bit i
  few X := by
    refine ⟨match X with | .ofVar y => {y} | .ofClause c => Finset.univ.image fun j => (τ.lit c j).1 | _ => ∅, ?_, ?_⟩
    · cases X
      case ofClause => exact Finset.card_image_le.trans (by simp)
      all_goals simp
    · intro w l hX hw
      rcases home_cases i hw with ⟨at', -⟩ | ⟨c, j, at', rfl, -⟩ <;> obtain rfl := hX.symm.trans at' <;> simp
  imitate π hπ X := by
    have forVar (y : τ.Var) : ∃ p, pattern p 0 = decide ((y, true) ∈ π) := (by decide : ∀ b, ∃ p, pattern p 0 = b) _
    have forClause (c : τ.Clause) : ∃ p, ∀ j, pattern p j = decide (negate (τ.lit c j) ∉ π) := by
      obtain ⟨l, hl, notFalse⟩ := hπ.safe _ (τ.clause_mem c)
      obtain ⟨j, rfl⟩ := ThreeCNF.mem_clause.1 hl
      exact exists_pattern _ ⟨j, decide_eq_true notFalse⟩
    choose p hp using forVar
    choose p' hp' using forClause
    refine ⟨match X with | .ofVar y => p y | .ofClause c => p' c | _ => 0, fun w l b hX hw value => ?_⟩
    have value : (l.1, l.2 == b) ∈ π := value
    have only := hπ.one_value _ value
    rcases home_cases i hw with ⟨at', shows⟩ | ⟨c, j, at', hl, shows⟩ <;> obtain rfl := hX.symm.trans at'
    · simp only [shows, hp]
      rcases l with ⟨y, _ | _⟩ <;> cases b <;> first | simpa using value | simpa using only
    · simp only [shows, hp', ← hl]
      rcases l with ⟨y, _ | _⟩ <;> cases b <;> first | simpa using value | simpa using only

theorem layout_fits (γ : Shuffle τ q M) : (layout i).Fits (projection γ) := by
  have of_entry {j ℓ l} {x : Content q M} (h : entry (V := τ.Var) j ℓ x = .lit l) : some ℓ = some l := by
    rcases x with _ | ⟨_, _, _⟩ <;> cases h
    rfl
  intro w l image
  cases w
  case value | carried => exact of_entry image
  all_goals cases image

/-! ## Moving the uncolored rows -/

variable (κ : Table τ q → Fin 10) (u : Table τ q → Fin M) (γ : Shuffle τ q M)

/-- In the component of a main table `X`, exchange the uncolored row with copy `u X` of the decoy of color `i` and pattern `κ X`. -/
noncomputable def exchange (o : Table τ q × Equiv.Perm (Fin 10)) : Equiv.Perm (Content q M) :=
  if o.1 = .root then 1 else Equiv.swap none (some (i, u o.1, o.2 (κ o.1)))

/-- Do so in all tables. This is a bijection, so the shuffle stays uniform. -/
noncomputable def move : Shuffle τ q M ≃ Shuffle τ q M := Equiv.mulLeft fun X => exchange i κ u (origin i X)

theorem content_move (X r) : content (move i κ u γ) X r = exchange i κ u (origin i X) (content γ X r) := by
  cases X
  case root => simp [content, exchange, origin]
  all_goals rfl

theorem label_move (ch t r) : label (move i κ u γ) ch t r = exchange i κ u (side i ch t) (label γ ch t r) := by
  unfold label
  split
  next first =>
    rw [Equiv.trans_apply, Equiv.trans_apply, content_move, origin_source, side, if_pos (by omega)]
    simp only [exchange]
    split
    · rfl
    · exact (relabel (twist ch)).injective.map_swap _ _ _
  next later => rw [content_move, origin_table i ch later]

/-- The other matchings do not change. -/
theorem mate_move {t : Fin q} (other : t ≠ i) (ch forward r) : mate (move i κ u γ) ch t forward r = mate γ ch t forward r := by
  have same : side i ch t.succ = side i ch t.castSucc :=
    if_congr (by have := Fin.val_ne_of_ne other; simp only [Fin.val_succ, Fin.val_castSucc]; omega) rfl rfl
  cases forward <;> simp [mate, Equiv.symm_apply_eq (e := label (move i κ u γ) _ _), label_move, same]

/-- Nor do the other colors. -/
theorem hasColor_exchange {w : Fin q} (other : w ≠ i) (o x) : hasColor (exchange i κ u o x) w = hasColor x w := by
  unfold exchange
  split
  · rfl
  · rw [Equiv.swap_apply_def]
    split_ifs <;> simp [*, hasColor, other.symm]

/-- A value is a fixed constant, unless its row is one of the `M` decoys that can change places with the uncolored row. -/
theorem entry_exchange {o : Table τ q × Equiv.Perm (Fin 10)} (main : o.1 ≠ .root) (j) (ℓ : Literal τ.Var) (x : Content q M) :
    (∃ c, ∀ u, entry j ℓ (exchange i κ u o x) = .const c) ∨
      ∃ m l, ∀ u, entry j ℓ (exchange i κ u o x) = if u o.1 = m then .lit l else .const (pattern (o.2 (κ o.1)) j) := by
  simp only [exchange, if_neg main]
  rcases x with _ | ⟨w, m, p⟩
  · exact .inl ⟨pattern (o.2 (κ o.1)) j, fun u => by simp [entry]⟩
  by_cases alike : w = i ∧ p = o.2 (κ o.1)
  · obtain ⟨rfl, rfl⟩ := alike
    refine .inr ⟨m, ℓ, fun u => ?_⟩
    by_cases here : u o.1 = m
    · simp [here, entry]
    · rw [if_neg here, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [Ne.symm here]), entry]
  · exact .inl ⟨pattern p j, fun u => by
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by rintro ⟨⟩; exact alike ⟨rfl, rfl⟩), entry]⟩

/-- **The secret sharing works:** the uncolored rows are hidden from a DNF that misses a share. -/
theorem hides_of_misses {F : DNF (Var τ q (rows q M))} (misses : ∀ t ∈ F, Misses i t) :
    (layout i).Hides (projection (τ := τ) (q := q) (M := M)) F M := by
  refine fun κ => ⟨move i κ, fun γ t ht l hl => ?_⟩
  have other := misses t ht l hl
  generalize l.1 = w at other
  cases w with
  | color X r w =>
    exact .inl ⟨hasColor (content γ X r) w, fun u => by
      simp only [projection, content_move, hasColor_exchange i κ u fun h => other (congrArg some h)]⟩
  | matched ch t r s =>
    exact .inl ⟨mate γ ch t true r = s, fun u => by simp only [projection, mate_move i κ u γ fun h => other (congrArg some h)]⟩
  | aux ch t forward r s =>
    exact .inl ⟨(mate γ ch t forward r).val < s.val, fun u => by
      simp only [projection, mate_move i κ u γ fun h => other (congrArg some h)]⟩
  | value y r =>
    simp only [Layout.Disguised, projection, content_move]
    exact entry_exchange i κ (o := (.ofVar y, 1)) (by simp) _ _ _
  | carried c j t r =>
    simp only [Layout.Disguised, projection, content_move, origin_table i (.toClause c j) (t := t.succ) (by simp)]
    exact entry_exchange i κ (by unfold side; split <;> simp [Chain.source, Chain.target]) _ _ _

/-- **Lemma 14.4.** The canonical tree of a `k`-DNF that misses a share has height `h` with probability at most `2⁻ʰ`. -/
theorem pr_deep_of_misses {F : DNF (Var τ q (rows q M))} (narrow : F.WidthAtMost k) (misses : ∀ t ∈ F, Misses i t)
    (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) :
    (unif (Shuffle τ q M)).pr (fun γ => Deep τ.toCNF (projection γ) F h) ≤ (1 / 2) ^ h :=
  (hides_of_misses i misses).pr_deep_le (layout_fits i) narrow hk hh hM

end DepthHierarchy.Switching
end

-- DepthHierarchy.Switching
section
/-!
# The switching lemma for tables (Section 14)

A narrow term that reads a value has too few other literals to touch every share. So the terms of a DNF fall into groups according
to the share that they miss. Each group collapses under the random projection, because the uncolored rows are hidden from it
(`pr_deep_of_misses`), and there are few groups, however many tables there are.
-/
namespace DepthHierarchy
open ProofSystems Complexity Lift

namespace Switching
open Classical
variable {τ : ThreeCNF} {q K M k h n : ℕ}

/-- **A narrow term misses a share.** If one of at most `n` literals reads a hidden value, they miss one of the first `n` shares. -/
theorem exists_missing_share {γ : Shuffle τ q M} {t y} (reads : Reads (projection γ) t y) (narrow : t.length ≤ n) (hq : n ≤ q) :
    ∃ i : Fin n, Misses (i.castLE hq) t := by
  obtain ⟨l, hl, s, image⟩ := reads
  have value : share l.1 = none := by
    generalize l.1 = w at image
    cases w <;> first | rfl | cases image
  by_contra touches_all
  have all (i : Option (Fin n)) : i.map (Fin.castLE hq) ∈ (t.map fun l => share l.1).toFinset := by
    rw [List.mem_toFinset, List.mem_map]
    cases i with
    | none => exact ⟨l, hl, value⟩
    | some i => exact by_contra fun none => touches_all ⟨i, fun l hl same => none ⟨l, hl, same⟩⟩
  have := (Finset.card_le_card_of_injOn (s := .univ) _ (fun i _ => all i)
    (Option.map_injective (Fin.castLE_injective hq)).injOn).trans (List.toFinset_card_le _)
  simp only [Finset.card_univ, Fintype.card_option, Fintype.card_fin, List.length_map] at this
  omega

/-- The group `F_i` of the terms that miss share `i`. -/
noncomputable def group (F : DNF (Var τ q K)) (i : Fin q) : DNF (Var τ q K) := F.filter (Misses i ·)

variable {F : DNF (Var τ q (rows q M))}

/-- The first `n` groups collapse together. -/
theorem pr_some_group_deep (narrow : F.WidthAtMost k) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : n ≤ q) :
    (unif (Shuffle τ q M)).pr (fun γ => ∃ i : Fin n, Deep τ.toCNF (projection γ) (group F (i.castLE hq)) h) ≤ n / 2 ^ h := by
  refine (Law.pr_exists_le_card_mul_const _ fun i : Fin n => pr_deep_of_misses (i.castLE hq)
    (fun t ht => narrow t (List.mem_filter.1 ht).1) (fun t ht => of_decide_eq_true (List.mem_filter.1 ht).2) hk hh hM).trans ?_
  simp [div_eq_mul_inv]

/-- **Lemma 14.2(a).** With `k` shares, a tree of height `k h` locally represents a `k`-DNF, except with probability `k 2⁻ʰ`. It runs
the trees of the groups one after another. -/
theorem switching_lemma_few_shares (narrow : F.WidthAtMost k) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : k ≤ q) :
    (unif (Shuffle τ q M)).pr (fun γ => ¬Shallow τ.toCNF (k * h) fun π => Satisfies ((projection γ).pull π) F) ≤ k / 2 ^ h := by
  refine (Law.pr_mono _ fun γ fails => by_contra fun short => fails ?_).trans (pr_some_group_deep narrow hk hh hM hq)
  have groups := Shallow.any fun i : Fin k => shallow_of_not_deep fun deep => short ⟨i, deep⟩
  have all := (Shallow.const (h := 0) (Satisfies ((projection γ).pull ∅) F)).or groups
  rw [Nat.zero_add] at all
  refine all.congr fun π => ⟨?_, fun ⟨t, ht, holds⟩ => ?_⟩
  · rintro (⟨t, ht, holds⟩ | ⟨i, t, ht, holds⟩)
    · exact ⟨t, ht, fun l hl => Projection.pull_mono _ (Set.empty_subset π) (holds l hl)⟩
    · exact ⟨t, (List.mem_filter.1 ht).1, holds⟩
  by_cases reads : ∃ y, Reads (projection γ) t y
  · obtain ⟨i, misses⟩ := exists_missing_share reads.choose_spec (narrow t ht) hq
    exact .inr ⟨i, t, List.mem_filter.2 ⟨ht, decide_eq_true misses⟩, holds⟩
  · -- A term that reads no hidden value has become a constant.
    refine .inl ⟨t, ht, fun l hl => ?_⟩
    have holds := holds l hl
    rw [Projection.mem_pull] at holds ⊢
    rcases image : projection γ l.1 with c | ⟨y, s⟩
    · rwa [image] at holds
    · exact absurd ⟨y, l, hl, s, image⟩ reads

/-- **Lemma 14.2(b).** With `k h` shares, a tree of height `h` will do, except with probability `k h 2⁻ʰ`. The terms along a path of
the canonical tree all miss one share, so the path lies in the tree of one group. -/
theorem switching_lemma_many_shares (narrow : F.WidthAtMost k) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : k * h ≤ q) :
    (unif (Shuffle τ q M)).pr (fun γ => ¬Shallow τ.toCNF h fun π => Satisfies ((projection γ).pull π) F) ≤
      (k * h : ℕ) / 2 ^ h := by
  refine (Law.pr_mono _ fun γ fails => ?_).trans (pr_some_group_deep narrow hk hh hM hq)
  obtain ⟨ts, length, p⟩ : Deep τ.toCNF (projection γ) F h := by_contra fun short => fails (shallow_of_not_deep short)
  obtain ⟨t, ht⟩ := List.exists_mem_of_length_pos (l := ts) (by omega)
  obtain ⟨y, l, hl, image⟩ := (p.causes t ht).2
  have few : ts.flatten.length ≤ k * h := by
    have := Complexity.sum_map_le_length_mul (l := ts) (f := List.length) (n := k) (fun t ht => narrow t (p.causes t ht).1)
    simpa [length, Nat.mul_comm] using this
  obtain ⟨i, misses⟩ := exists_missing_share ⟨l, List.mem_flatten_of_mem ht hl, image⟩ few hq
  exact ⟨i, ts, length, p.filter fun t ht => decide_eq_true fun l hl => misses l (List.mem_flatten_of_mem ht hl)⟩

/-! ## Many DNFs at once -/

theorem exists_dnf {W : Type} [Finite W] {P : Set (Literal W) → Prop} (narrow : Narrow k P) :
    ∃ F : DNF W, F.WidthAtMost k ∧ ∀ π, Satisfies π F ↔ P π := by
  have := Fintype.ofFinite W
  let terms := Finset.univ.filter fun t : Finset (Literal W) => t.card ≤ k ∧ ∀ π : Set _, (∀ l ∈ t, l ∈ π) → P π
  have mem {t} : t ∈ terms.toList ↔ t.card ≤ k ∧ ∀ π : Set _, (∀ l ∈ t, l ∈ π) → P π := by
    simp only [terms, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨terms.toList.map Finset.toList, List.forall_mem_map.2 fun t ht => by simpa using (mem.1 ht).1, fun π => ⟨?_, fun hπ => ?_⟩⟩
  · rintro ⟨_, listed, holds⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 listed
    exact (mem.1 ht).2 π fun l hl => holds l (Finset.mem_toList.2 hl)
  · obtain ⟨t, short, holds, enough⟩ := narrow π hπ
    exact ⟨t.toFinset.toList, List.mem_map_of_mem (mem.2 ⟨t.toFinset_card_le.trans short,
      fun π' h => enough π' fun l hl => h l (List.mem_toFinset.2 hl)⟩), fun l hl => holds l (by simpa using hl)⟩

/-- By a union bound, one outcome of the random projection serves `S` DNFs. -/
theorem switches_of_pr_le {S D : ℕ} (hS : S * n < 2 ^ h) (each : ∀ F : DNF (Var τ q (rows q M)), F.WidthAtMost k →
      (unif (Shuffle τ q M)).pr (fun γ => ¬Shallow τ.toCNF D fun π => Satisfies ((projection γ).pull π) F) ≤ n / 2 ^ h) :
    Switches (lift q M τ).toCNF τ.toCNF S k D := by
  intro ι s P few narrow
  have rare : (unif (Shuffle τ q M)).pr (fun γ => ∃ j ∈ s, ¬Shallow τ.toCNF D fun π => P j ((projection γ).pull π)) < 1 := by
    refine (Law.pr_exists_mem_le_card_mul _ s (p := n / 2 ^ h) fun j hj => ?_).trans_lt ?_
    · obtain ⟨F, width, same⟩ := exists_dnf (narrow j hj)
      simpa only [same] using each F width
    · rw [← mul_div_assoc, div_lt_one (by positivity)]
      exact_mod_cast (Nat.mul_le_mul_right n few).trans_lt hS
  obtain ⟨γ, -, good⟩ := Law.exists_not_of_pr_lt_one _ rare
  exact ⟨projection γ, projection_preserves γ, fun j hj => by_contra fun fails => good ⟨j, hj, fails⟩⟩

end Switching

open Switching
variable {q M k h S : ℕ}

/-- With as many shares as a term has literals, `S` DNFs collapse together to trees of height `k h`. -/
theorem switches_few_shares (τ : ThreeCNF) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : k ≤ q)
    (hS : S * k < 2 ^ h) : Switches (lift q M τ).toCNF τ.toCNF S k (k * h) :=
  switches_of_pr_le hS fun _ narrow => switching_lemma_few_shares narrow hk hh hM hq

/-- With `h` times as many shares, they collapse to trees of height `h`. -/
theorem switches_many_shares (τ : ThreeCNF) (hk : 1 ≤ k) (hh : 1 ≤ h) (hM : 2 ^ 14 * k ≤ M) (hq : k * h ≤ q)
    (hS : S * (k * h) < 2 ^ h) : Switches (lift q M τ).toCNF τ.toCNF S k h :=
  switches_of_pr_le hS fun _ narrow => switching_lemma_many_shares narrow hk hh hM hq

end DepthHierarchy
end

-- DepthHierarchy.LowerBound
section
/-!
# The separating formulas can be defended against narrow gates (Lemma 15.3)

Undo the `d + 1` lifts, last first. Each projection turns one level into trees, and what is left is the ordering principle,
which has an adversary. The files `Sequent`, `Res` and `Frege` in the folder `LowerBound` show that a short refutation would catch
the resulting defender.
-/
namespace DepthHierarchy
open ProofSystems LK

/-- Renaming the variables is undone by a projection. -/
theorem ThreeCNF.Renamed.exists_projection {W : Type} {τ : ThreeCNF} {name : τ.Var → W} {Φ : CNF W} (R : τ.Renamed name Φ) :
    ∃ σ : Projection W τ.Var, σ.Preserves Φ τ.toCNF := by
  let σ : Projection W τ.Var := Function.extend name (fun v => .lit (v, true)) fun _ => .const true
  have named (π v b) : (name v, b) ∈ σ.pull π ↔ (v, b) ∈ π := by
    simp only [Projection.mem_pull, σ, R.injective.extend_apply, Image.Is, Bool.true_beq]
  refine ⟨σ, fun π hπ => ⟨?_, fun C hC => ?_⟩⟩
  · rintro ⟨w, b⟩
    by_cases h : ∃ v, name v = w
    · obtain ⟨v, rfl⟩ := h
      rw [negate_mk, named, named]
      exact hπ.one_value (v, b)
    · simp only [Projection.mem_pull, negate_mk, σ, Function.extend_apply' _ _ _ h, Image.Is]
      rintro rfl
      simp
  · obtain ⟨c, rfl⟩ := (R.mem_iff C).1 hC
    obtain ⟨l, hl, safe⟩ := hπ.safe _ (τ.clause_mem c)
    exact ⟨_, List.mem_map_of_mem hl, by rwa [negate_mk, named]⟩

/-- The union bound has room for `2^(n+1)` formulas. -/
private theorem union_bound_room {k n : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n) : 2 ^ (n + 1) * (k * (8 * n) * (8 * n)) < 2 ^ (8 * n) := by
  have small : n < 2 ^ n := Nat.lt_two_pow_self
  calc 2 ^ (n + 1) * (k * (8 * n) * (8 * n))
      ≤ 2 ^ (n + 1) * (2 ^ n * (8 * 2 ^ n) * (8 * n)) := by gcongr; omega
    _ < 2 ^ (n + 1) * (2 ^ n * (8 * 2 ^ n) * (8 * 2 ^ n)) := by gcongr
    _ = 2 ^ (4 * n + 7) := by ring
    _ ≤ 2 ^ (8 * n) := Nat.pow_le_pow_right (by omega) (by omega)

/-- **Lemma 15.3.** -/
theorem separating_defensible {W : Type} {d k n : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) {name} {Φ : CNF W}
    (R : (separating d k n).Renamed name Φ) : Defensible Φ (d + 1) k (2 ^ (n + 1)) (4 * n) := by
  intro 𝒟 few deep
  have room := union_bound_room hn hkn
  let h := 8 * n
  let D := k * h
  have hh : 1 ≤ h := by omega
  have hD : k ≤ D := Nat.le_mul_of_pos_right k hh
  have few := (Defender.layers_few (k := k)).trans few
  have narrow := fun g (_ : g ∈ (Defender.layers k 𝒟).gates) => Defender.layers_narrow (k := k) (𝒟 := 𝒟) g
  -- The bottom gates are trees of height `k`.
  obtain ⟨σ, hσ⟩ := R.exists_projection
  have E₀ := Evaluation.initial (C := Defender.layers k 𝒟) σ hσ (Defender.layers_shallow hk)
  -- The last lift has `k` shares, and undoing it turns the next level into trees of height `D`.
  have last := switches_few_shares (S := 2 ^ (n + 1)) (liftTimes (D * h) (2 ^ 14 * D) (OP (D * h)) d) hk hh le_rfl le_rfl
    ((Nat.mul_le_mul_left _ (hD.trans (Nat.le_mul_of_pos_right D hh))).trans_lt room)
  obtain ⟨E₁⟩ := E₀.extend few narrow (by rw [Nat.one_mul]; exact last) hD
  -- The other `d` lifts have `D h` shares, and take care of the other `d` levels.
  obtain ⟨E⟩ := E₁.descend few narrow (fun τ => by
    rw [Nat.one_mul]
    exact (switches_many_shares τ (hk.trans hD) hh le_rfl le_rfl room).mono (Nat.le_mul_of_pos_left h hk)) d
  -- The adversary for the ordering principle can answer `4 n` of the trees at a time.
  obtain ⟨H, S⟩ := OP.consistent (D * h)
  refine ⟨Defender.ofEvaluation E S ?_ (by rwa [Nat.add_comm])⟩
  exact (Nat.le_div_iff_mul_le (by omega)).2 (le_of_eq (by simp only [h]; ring))

end DepthHierarchy
end

/-! ## The one-sided calculus in the question -/
namespace Transfer
open OMA.S_opg_f_d_versus_f_d_1 DepthHierarchy ProofSystems

abbrev F := LK.Formula ℕ
abbrev L := LK.Line ℕ
abbrev Cl := Clause ℕ
abbrev Cs := CNF ℕ

theorem inductF {P : Formula → Prop} (lit : ∀ p b, P (.lit p b))
    (conj : ∀ l, (∀ a ∈ l, P a) → P (.conj l))
    (disj : ∀ l, (∀ a ∈ l, P a) → P (.disj l)) (a : Formula) : P a :=
  Formula.rec (motive_1 := P) (motive_2 := fun l => ∀ t ∈ l, P t)
    lit conj disj (by simp) (fun _ _ u v => List.forall_mem_cons.2 ⟨u,v⟩) a

theorem att {α β : Type} (l : List α) (f : α → β) :
    (l.attach.map fun a => f a.val) = l.map f := by
  simpa only [List.map_map, Function.comp_def] using
    congrArg (List.map f) (List.attach_map_subtype_val l)

@[simp] theorem negAnd (l : Sequent) : (Formula.conj l).neg = .disj (l.map Formula.neg) := by
  rw [Formula.neg, att l Formula.neg]
@[simp] theorem negOr (l : Sequent) : (Formula.disj l).neg = .conj (l.map Formula.neg) := by
  rw [Formula.neg, att l Formula.neg]
@[simp] theorem negLit (p b) : (Formula.lit p b).neg = .lit p (!b) := by rw [Formula.neg]
@[simp] theorem szAnd (l : Sequent) : (Formula.conj l).size = 1 + (l.map Formula.size).sum := by
  rw [Formula.size, att l Formula.size]
@[simp] theorem szOr (l : Sequent) : (Formula.disj l).size = 1 + (l.map Formula.size).sum := by
  rw [Formula.size, att l Formula.size]
@[simp] theorem szLit (p b) : (Formula.lit p b).size = 1 := by rw [Formula.size]
@[simp] theorem dpLit (p b) : (Formula.lit p b).depth = 0 := by rw [Formula.depth]

theorem fold_le (l : Sequent) (f : Formula → ℕ) (d : ℕ) :
    (l.attach.map fun a => f a.val).foldr max 0 ≤ d ↔ ∀ a ∈ l, f a ≤ d := by
  rw [att l f]
  induction l <;> simp [*]

theorem dpAnd (l : Sequent) (d : ℕ) : (Formula.conj l).depth ≤ d ↔
    ∀ a ∈ l, a.depth + (if a.isConj then 0 else 1) ≤ d := by
  rw [Formula.depth]
  exact fold_le l (fun a => a.depth + if a.isConj then 0 else 1) d

theorem dpOr (l : Sequent) (d : ℕ) : (Formula.disj l).depth ≤ d ↔
    ∀ a ∈ l, a.depth + (if a.isDisj then 0 else 1) ≤ d := by
  rw [Formula.depth]
  exact fold_le l (fun a => a.depth + if a.isDisj then 0 else 1) d

theorem evAnd (v) (l : Sequent) : (Formula.conj l).eval v ↔ ∀ a ∈ l, a.eval v := by
  rw [Formula.eval]
  simp [Subtype.forall]
theorem evOr (v) (l : Sequent) : (Formula.disj l).eval v ↔ ∃ a ∈ l, a.eval v := by
  rw [Formula.eval]
  simp [Subtype.exists]

theorem evNeg (v) (a : Formula) : a.neg.eval v ↔ ¬a.eval v := by
  induction a using inductF with
  | lit p b => rw [negLit, Formula.eval, Formula.eval]; cases v p <;> cases b <;> simp
  | conj l ih =>
    rw [negAnd, evOr, evAnd]
    constructor
    · rintro ⟨_, h, hv⟩ he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
      exact (ih a ha).1 hv (he a ha)
    · intro h
      push Not at h
      obtain ⟨a, ha, hn⟩ := h
      exact ⟨_, List.mem_map_of_mem ha, (ih a ha).2 hn⟩
  | disj l ih =>
    rw [negOr, evAnd, evOr, List.forall_mem_map]
    exact ⟨fun h ⟨a, ha, hv⟩ => (ih a ha).1 (h a ha) hv,
      fun h a ha => (ih a ha).2 fun hv => h ⟨a, ha, hv⟩⟩

theorem sound {π : List Sequent} (h : IsDerivation π) (v : ℕ → Bool) :
    ∀ Γ ∈ π, ∃ a ∈ Γ, a.eval v := by
  induction π with
  | nil => simp
  | cons Γ π ih =>
    rw [IsDerivation] at h
    have ok := ih h.1
    refine List.forall_mem_cons.2 ⟨?_, ok⟩
    by_contra none
    have use {a : Formula} (hs : ∃ Δ ∈ π, Δ ⊆ a :: Γ) : a.eval v := by
      obtain ⟨Δ, hΔ, sub⟩ := hs
      obtain ⟨b, hb, hv⟩ := ok _ hΔ
      rcases List.mem_cons.1 (sub hb) with rfl|hg
      · exact hv
      · exact False.elim (none ⟨b, hg, hv⟩)
    rcases h.2 with ⟨p, hp, hn⟩|⟨Δ, hΔ, sub⟩|⟨l, hl, hs⟩|⟨l, hl, a, ha, hs⟩|⟨a, hp, hn⟩
    · cases hv : v p
      · exact none ⟨_, hn, by rw [Formula.eval]; exact hv⟩
      · exact none ⟨_, hp, by rw [Formula.eval]; exact hv⟩
    · obtain ⟨a, ha, hv⟩ := ok _ hΔ
      exact none ⟨a, sub ha, hv⟩
    · exact none ⟨_, hl, (evAnd v l).2 fun a ha => use (hs a ha)⟩
    · exact none ⟨_, hl, (evOr v l).2 ⟨a, ha, use hs⟩⟩
    · exact (evNeg v a).1 (use hn) (use hp)

def litOf (a : Literal ℕ) : Formula := .lit a.1 a.2
def block (C : Cl) : Formula := .conj (C.map fun a => litOf (negate a))
def body (Ψ : Cs) (m : ℕ) : Sequent := Ψ.map block ++ List.replicate m (.disj [])
def target (Ψ : Cs) (m : ℕ) : Formula := .disj (body Ψ m)

theorem dpBlock (C : Cl) : (block C).depth ≤ 1 :=
  (dpAnd _ _).2 (List.forall_mem_map.2 fun a _ => by simp [litOf, Formula.isConj])

theorem dpTarget (Ψ : Cs) (m) : (target Ψ m).depth ≤ 2 := by
  refine (dpOr _ _).2 (List.forall_mem_append.2 ⟨List.forall_mem_map.2 ?_, ?_⟩)
  · intro C _
    have := dpBlock C
    split <;> omega
  · intro a ha
    obtain rfl := (List.mem_replicate.1 ha).2
    simp [Formula.depth, Formula.isDisj]

def triples (Ψ : Cs) := ∀ C ∈ Ψ, ∃ a b c, C = [a,b,c]

theorem szTarget {Ψ : Cs} (w : triples Ψ) (m) :
    (target Ψ m).size = 1 + (Ψ.length * 4 + m) := by
  have h : (Ψ.map block |>.map Formula.size).sum = Ψ.length * 4 := by
    induction Ψ with
    | nil => simp
    | cons C Ψ ih =>
      obtain ⟨a,b,c,rfl⟩ := w C (.head _)
      have eq := ih fun D h => w D (.tail _ h)
      rw [List.map_cons, List.map_cons, List.sum_cons, eq, List.length_cons, Nat.succ_mul]
      simp [block,litOf,Nat.add_comm]
  rw [target, szOr, body, List.map_append, List.sum_append, h]
  simp

/-! ## Turning a refutation into a proof of the disjunction of the negated clauses -/

theorem restrictSteps {Φ : Cs} {lines : List L} (h : Derivation (LK.Infers Φ) lines) :
    ∃ Ψ : Cs, Ψ ⊆ Φ ∧ Ψ.length ≤ lines.length ∧ Derivation (LK.Infers Ψ) lines := by
  induction h with
  | nil => exact ⟨[], by simp, le_rfl, .nil⟩
  | @cons ls ps Γ _ step prev ih =>
    obtain ⟨Ψ, sub, len, deriv⟩ := ih
    by_cases cl : ∃ C ∈ Φ, Γ = C.map LK.Formula.lit
    · obtain ⟨C,hC,rfl⟩ := cl
      refine ⟨C :: Ψ, List.cons_subset.2 ⟨hC,sub⟩, by simpa using len, ?_⟩
      refine (deriv.mono (R' := LK.Infers (C :: Ψ)) ?_).cons (.clause (.head _)) (by simp)
      intro p g r
      cases r with
      | clause hc => exact .clause (.tail _ hc)
      | excludedMiddle y => exact .excludedMiddle y
      | weaken hs => exact .weaken hs
      | cut φ Γ => exact .cut φ _
      | or Γ ha => exact .or Γ ha
      | and Θ Γ => exact .and Θ Γ
    · refine ⟨Ψ, sub, by simp; omega, deriv.cons ?_ prev⟩
      cases step with
      | clause hc => exact False.elim (cl ⟨_,hc,rfl⟩)
      | excludedMiddle y => exact .excludedMiddle y
      | weaken hs => exact .weaken hs
      | cut φ Γ => exact .cut φ _
      | or Γ ha => exact .or Γ ha
      | and Θ Γ => exact .and Θ Γ

def embed : F → Formula
  | .lit a => litOf a
  | .and l => .conj (l.map embed)
  | .or l => .disj (l.map embed)

theorem emNeg (φ : F) : embed φ.neg = (embed φ).neg := by
  induction φ using LK.Formula.induction with
  | lit a => simp [embed,litOf]
  | or l ih | and l ih =>
    simp only [LK.Formula.neg_or,LK.Formula.neg_and,embed,negAnd,negOr,List.map_map]
    exact congrArg _ (List.map_congr_left ih)

@[simp] theorem emSize (φ : F) : (embed φ).size = φ.size := by
  induction φ using LK.Formula.induction with
  | lit a => simp [embed,litOf]
  | or l ih | and l ih =>
    simp only [embed, szAnd, szOr, List.map_map, LK.Formula.size_and, LK.Formula.size_or]
    rw [Nat.add_comm, List.map_congr_left (f := Formula.size ∘ embed) (g := LK.Formula.size) ih]

theorem emDepth {d : ℕ} {φ : F} (h : LK.Depth d φ) : (embed φ).depth ≤ d := by
  induction h with
  | lit a => simp [embed,litOf]
  | and _ ih =>
    rw [embed, dpAnd, List.forall_mem_map]
    intro a ha
    have := ih a ha
    split <;> omega
  | or _ ih =>
    rw [embed, dpOr, List.forall_mem_map]
    intro a ha
    have := ih a ha
    split <;> omega

def row (T : Formula) (Γ : L) : Sequent := Γ.map embed ++ [T]

@[simp] theorem rowCons (T : Formula) (a : F) (Γ : L) :
    row T (a :: Γ) = embed a :: row T Γ := rfl

theorem rowSize (T : Formula) (Γ : L) :
    Sequent.size (row T Γ) + 1 = LK.Line.size Γ + T.size := by
  simp [row, Sequent.size, LK.Line.size, Function.comp_def, Nat.add_right_comm]

def bounded (d : ℕ) (Γ : Sequent) := ∀ a ∈ Γ, a.depth ≤ d

theorem rowBound {d T Γ} (hT : Formula.depth T ≤ d) (hΓ : ∀ a ∈ Γ, LK.Depth d a) :
    bounded d (row T Γ) :=
  List.forall_mem_append.2 ⟨List.forall_mem_map.2 fun a ha => emDepth (hΓ a ha),
    List.forall_mem_singleton.2 hT⟩

structure Good (d : ℕ) (π : List Sequent) : Prop where
  deriv : IsDerivation π
  bound : ∀ Γ ∈ π, bounded d Γ

theorem Good.add {d π Γ} (p : Good d π) (b : bounded d Γ) (i : Inference π Γ) :
    Good d (Γ :: π) :=
  ⟨by rw [IsDerivation]; exact ⟨p.deriv,i⟩, List.forall_mem_cons.2 ⟨b,p.bound⟩⟩

def pair (a : Literal ℕ) : Sequent := [litOf a, litOf (negate a)]

theorem Good.pair {d π} (p : Good d π) (a : Literal ℕ) : Good d (pair a :: π) := by
  refine p.add (by simp [bounded, Transfer.pair, litOf]) (.inl ⟨a.1, ?_⟩)
  rcases a with ⟨a,_|_⟩ <;> simp [Transfer.pair,litOf]

@[simp] theorem psCons (Γ π) : proofSize (Γ :: π) = Sequent.size Γ + proofSize π := by
  simp [proofSize]

@[simp] theorem pairSize (a) : Sequent.size (pair a) = 2 := by
  simp [Sequent.size,pair,litOf]

theorem clauseStep {Ψ : Cs} {m d π} (hd : 2 ≤ d) (w : triples Ψ) (p : Good d π)
    {C} (hc : C ∈ Ψ) :
    let Γ := row (target Ψ m) (C.map LK.Formula.lit)
    ∃ ρ, Good d ρ ∧ π ⊆ ρ ∧ Γ ∈ ρ ∧ proofSize ρ ≤ proofSize π + 2 * (target Ψ m).size + 16 := by
  intro Γ
  obtain ⟨a,b,c,eq⟩ := w C hc
  let Q := pair a :: pair b :: pair c :: π
  have q : Good d Q := ((p.pair c).pair b).pair a
  have bg : bounded d Γ := rowBound ((dpTarget _ _).trans hd) (List.forall_mem_map.2 fun _ _ => .lit _)
  have step : Inference Q (block C :: Γ) := by
    refine .inr (.inr (.inl ⟨_, .head _, List.forall_mem_map.2 ?_⟩))
    intro t ht
    have mem : litOf t ∈ Γ := List.mem_append_left _ (List.mem_map.2
      ⟨_, List.mem_map_of_mem ht, by rw [embed]⟩)
    refine ⟨pair t, ?_, List.cons_subset.2 ⟨.tail _ (.tail _ mem), ?_⟩⟩
    · rw [eq] at ht
      simp at ht
      rcases ht with rfl|rfl|rfl <;> simp [Q]
    · exact List.cons_subset.2 ⟨.head _, by simp⟩
  have q' := q.add (List.forall_mem_cons.2 ⟨(dpBlock C).trans (by omega),bg⟩) step
  have last : Inference ((block C :: Γ) :: Q) Γ := by
    refine .inr (.inr (.inr (.inl ⟨body Ψ m, ?_, block C, ?_, _, .head _, List.Subset.refl _⟩)))
    · exact List.mem_append_right _ (.head _)
    · exact List.mem_append_left _ (List.mem_map_of_mem hc)
  refine ⟨_, q'.add bg last, fun _ h => .tail _ (.tail _ (.tail _ (.tail _ (.tail _ h)))), .head _, ?_⟩
  have sg : Sequent.size Γ = 3 + (target Ψ m).size := by
    simp [Γ,eq,row,Sequent.size,embed,litOf]; omega
  have sb : Sequent.size (block C :: Γ) = 4 + Sequent.size Γ := by
    simp [Sequent.size, eq,block,litOf]
  simp only [Q, psCons, pairSize, sb, sg]
  omega

theorem transferStep {Ψ : Cs} {ps Γ} (r : LK.Infers Ψ ps Γ) {T π}
    (prev : ∀ l ∈ ps, row T l ∈ π) (nc : ¬ ∃ C ∈ Ψ, Γ = C.map LK.Formula.lit) :
    Inference π (row T Γ) := by
  cases r with
  | clause hc => exact False.elim (nc ⟨_,hc,rfl⟩)
  | excludedMiddle y =>
    exact .inl ⟨y, by simp [row,embed,litOf]⟩
  | @weaken Γ Δ sub =>
    refine .inr (.inl ⟨_, prev _ (.head _), ?_⟩)
    exact fun a ha => List.mem_append.2 ((List.mem_append.1 ha).imp (fun h => List.map_subset embed sub h) id)
  | cut φ Γ =>
    refine .inr (.inr (.inr (.inr ⟨embed φ, ⟨_, prev _ (.head _), List.Subset.refl _⟩,
      _, prev _ (.tail _ (.head _)), ?_⟩)))
    rw [rowCons, emNeg]
    exact List.Subset.refl _
  | @or θ Θ Γ hθ =>
    rw [rowCons,embed]
    refine .inr (.inr (.inr (.inl ⟨_, .head _, _, List.mem_map_of_mem hθ, _, prev _ (.head _), ?_⟩)))
    exact List.cons_subset.2 ⟨.head _, fun _ h => .tail _ (.tail _ h)⟩
  | and Θ Γ =>
    rw [rowCons,embed]
    refine .inr (.inr (.inl ⟨_, .head _, List.forall_mem_map.2 ?_⟩))
    intro a ha
    refine ⟨_, prev _ (List.mem_map_of_mem ha), ?_⟩
    exact List.cons_subset.2 ⟨.head _, fun _ h => .tail _ (.tail _ h)⟩

theorem simulate {Ψ : Cs} {m d} (hd : 2 ≤ d) (w : triples Ψ)
    {ls} (h : Derivation (LK.Infers Ψ) ls) (depth : ∀ Γ ∈ ls, ∀ a ∈ Γ, LK.Depth d a) :
    ∃ π, Good d π ∧ (∀ Γ ∈ ls, row (target Ψ m) Γ ∈ π) ∧
      proofSize π ≤ LK.size ls * (2 * (target Ψ m).size + 16) := by
  induction h with
  | nil => exact ⟨[], ⟨by trivial, by simp⟩, by simp, Nat.zero_le _⟩
  | @cons ls ps Γ _ step sub ih =>
    let T := target Ψ m
    obtain ⟨π, p, mem, len⟩ := ih fun Δ hΔ => depth Δ (.tail _ hΔ)
    have one : 1 ≤ LK.Line.size Γ := Nat.succ_pos _
    have cost : ∃ ρ, Good d ρ ∧ π ⊆ ρ ∧ row T Γ ∈ ρ ∧
        proofSize ρ ≤ proofSize π + LK.Line.size Γ * (2 * T.size + 16) := by
      by_cases cl : ∃ C ∈ Ψ, Γ = C.map LK.Formula.lit
      · obtain ⟨C,hC,rfl⟩ := cl
        obtain ⟨ρ,g,s,y,z⟩ := clauseStep (m := m) hd w p hC
        exact ⟨ρ,g,s,y,by rw [Nat.add_assoc] at z; exact z.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ one) _)⟩
      · have r := transferStep step (T := T) (π := π) (fun l hl => mem _ (sub hl)) cl
        refine ⟨_, p.add (rowBound ((dpTarget _ _).trans hd) (depth Γ (.head _))) r,
          by simp, .head _, ?_⟩
        rw [psCons, Nat.mul_add]
        have hr := rowSize T Γ
        have hm := Nat.le_mul_of_pos_left (2 * T.size) one
        dsimp only [T] at hr hm ⊢
        omega
    obtain ⟨ρ,g,s,y,z⟩ := cost
    refine ⟨ρ,g,List.forall_mem_cons.2 ⟨y,fun Δ hΔ => s (mem Δ hΔ)⟩,z.trans ?_⟩
    rw [show LK.size (Γ :: ls) = LK.Line.size Γ + LK.size ls by simp [LK.size],Nat.add_mul]
    exact (Nat.add_le_add_right len _).trans_eq (Nat.add_comm _ _)

theorem upper {Ψ : Cs} {m d} (hd : 2 ≤ d) (w : triples Ψ) {ls}
    (r : LK.Refutation (LK.Depth d) Ψ ls) :
    ∃ π, IsFdProof d π (target Ψ m) ∧ proofSize π ≤ (LK.size ls + 1) * (2 * (target Ψ m).size + 16) := by
  obtain ⟨π,p,mem,len⟩ := simulate (m := m) hd w r.derivation r.allowed
  have h : [target Ψ m] ∈ π := mem [] r.empty
  have g := p.add (p.bound _ h) (.inr (.inl ⟨_, h, List.Subset.refl _⟩))
  refine ⟨_, ⟨rfl, g.deriv, g.bound⟩, ?_⟩
  rw [psCons, Nat.succ_mul, Sequent.size, List.map_singleton, List.sum_singleton]
  omega

/-! ## Flattening adjacent gates of the same kind -/

def ors : F → L
  | .or l => l
  | a => [a]

def ands : F → L
  | .and l => l
  | a => [a]

def flat : Formula → F
  | .lit p b => .lit (p,b)
  | .conj l => .and ((l.map flat).flatMap ands)
  | .disj l => .or ((l.map flat).flatMap ors)

theorem andsNeg (a : F) : ands a.neg = (ors a).map LK.Formula.neg := by
  cases a <;> simp [ands,ors]
theorem orsNeg (a : F) : ors a.neg = (ands a).map LK.Formula.neg := by
  cases a <;> simp [ands,ors]

theorem flatNeg (a : Formula) : flat a.neg = (flat a).neg := by
  induction a using inductF with
  | lit p b => simp [flat,negate]
  | conj l ih | disj l ih =>
    simp only [negAnd, negOr, flat, LK.Formula.neg_or, LK.Formula.neg_and,
      List.map_flatMap, List.flatMap_map]
    exact congrArg _ (List.flatMap_congr fun θ hθ => by simp only [ih θ hθ, andsNeg, orsNeg])

def Under (k d : ℕ) (l : L) := ∀ a ∈ l, ∃ e < d, LK.DepthFanIn e k a

theorem gates {k d l} (h : Under k d l) :
    LK.DepthFanIn d k (.and l) ∧ LK.DepthFanIn d k (.or l) := by
  cases d with
  | zero =>
    cases l with
    | nil => exact ⟨.bottomAnd (ls := []) (Nat.zero_le _), .bottomOr (ls := []) (Nat.zero_le _)⟩
    | cons a l => obtain ⟨e,he,_⟩ := h a (.head _); omega
  | succ d =>
    have h' : ∀ a ∈ l, LK.DepthFanIn d k a := by
      intro a ha
      obtain ⟨e,he,h⟩ := h a ha
      exact h.mono (by omega) le_rfl
    exact ⟨.and h', .or h'⟩

theorem flatBounds (k : ℕ) (a : Formula) :
    LK.DepthFanIn a.depth k (flat a) ∧
    Under k (a.depth + if a.isConj then 0 else 1) (ands (flat a)) ∧
    Under k (a.depth + if a.isDisj then 0 else 1) (ors (flat a)) := by
  induction a using inductF with
  | lit p b =>
    simp only [flat, dpLit, Formula.isConj, Formula.isDisj, ands, ors, Under,
      List.forall_mem_singleton]
    exact ⟨.lit _, ⟨0,Nat.zero_lt_succ _,.lit _⟩, ⟨0,Nat.zero_lt_succ _,.lit _⟩⟩
  | conj l ih =>
    have h : Under k (Formula.conj l).depth ((l.map flat).flatMap ands) := by
      intro b hb
      obtain ⟨_, hm, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
      obtain ⟨e, he, h⟩ := (ih a ha).2.1 b hb
      exact ⟨e, he.trans_le ((dpAnd _ _).1 le_rfl a ha),h⟩
    rw [flat]
    exact ⟨(gates h).1, h, List.forall_mem_singleton.2 ⟨_, Nat.lt_succ_self _, (gates h).1⟩⟩
  | disj l ih =>
    have h : Under k (Formula.disj l).depth ((l.map flat).flatMap ors) := by
      intro b hb
      obtain ⟨_, hm, hb⟩ := List.mem_flatMap.1 hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hm
      obtain ⟨e, he, h⟩ := (ih a ha).2.2 b hb
      exact ⟨e, he.trans_le ((dpOr _ _).1 le_rfl a ha),h⟩
    rw [flat]
    exact ⟨(gates h).2, List.forall_mem_singleton.2 ⟨_, Nat.lt_succ_self _, (gates h).2⟩, h⟩

def query (Γ : Sequent) : F := .or (Γ.map flat)
def tests (Γ : Sequent) : L :=
  query Γ :: (Γ.map flat ++ (Γ.map flat).map LK.Formula.neg)

theorem testBound {π} (der : IsDerivation π) : (π.flatMap tests).length ≤ 3 * proofSize π := by
  induction π with
  | nil => simp
  | cons Γ π ih =>
    obtain ⟨a,ha,_⟩ := sound der (fun _ => false) Γ (.head _)
    have pos := List.length_pos_of_mem ha
    have le : Γ.length ≤ Sequent.size Γ := by
      have p : ∀ a ∈ Γ, 1 ≤ a.size := by
        intro a _
        cases a <;> simp
      simpa [Sequent.size] using List.length_le_sum_of_one_le (Γ.map Formula.size)
        (List.forall_mem_map.2 p)
    rw [IsDerivation] at der
    have := ih der.1
    simp only [List.flatMap_cons, List.length_append, tests, List.length_cons, List.length_map, psCons]
    omega

theorem testDepth {d Γ} (k) (b : bounded d Γ) : ∀ a ∈ tests Γ, LK.DepthFanIn (d+1) k a := by
  have all : ∀ a ∈ Γ.map flat, LK.DepthFanIn d k a :=
    List.forall_mem_map.2 fun a ha => (flatBounds k a).1.mono (b a ha) le_rfl
  exact List.forall_mem_cons.2 ⟨.or all, List.forall_mem_append.2
    ⟨fun a ha => (all a ha).mono d.le_succ le_rfl,
     List.forall_mem_map.2 fun a ha => (all a ha).neg.mono d.le_succ le_rfl⟩⟩

section
variable {Φ : Cs} {D : F → Prop} {r : ℕ} (A : Defender Φ D r)
variable {Γ Δ : Sequent} {K : Set F}

structure Tracks (D : F → Prop) (Γ : Sequent) : Prop where
  line : D (query Γ)
  pos : ∀ a ∈ Γ, D (flat a)
  neg : ∀ a ∈ Γ, D (flat a).neg

theorem tracks (h : ∀ f ∈ tests Γ, D f) : Tracks D Γ :=
  ⟨h _ (.head _), fun _ ha => h _ (.tail _ (List.mem_append_left _ (List.mem_map_of_mem ha))),
    fun _ ha => h _ (.tail _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem ha))))⟩

def Decided (x : F) (K : Set F) := x ∈ K ∨ x.neg ∈ K

theorem forces {a} (t : Tracks D Δ) (ok : A.Accepts (Δ.map flat)) (hK : A.Shows K)
    (dec : Decided (query Δ) K) (no : ∀ x ∈ Γ.map flat, x ∉ K) (sub : Δ ⊆ a :: Γ) :
    a ∈ Δ ∧ flat a ∈ K := by
  obtain ⟨_,hxm,hv⟩ := ok.member t.line hK dec
  obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hxm
  rcases List.mem_cons.1 (sub hx) with rfl|hg
  · exact ⟨hx,hv⟩
  · exact False.elim (no _ (List.mem_map_of_mem hg) hv)

theorem trueOr {a : F} (hK : A.Shows K) (d : D a) (yes : a ∈ K) :
    ∃ x ∈ ors a, x ∈ K := by
  cases a with
  | or l => exact A.or_true hK d yes
  | _ => exact ⟨_,.head _,yes⟩

theorem trueAnd {a x : F} (hK : A.Shows K) (d : D a.neg) (yes : a ∈ K)
    (hx : x ∈ ands a) : x.neg ∉ K := by
  cases a with
  | and l =>
    rw [LK.Formula.neg_and] at d
    exact A.or_false hK d (by simpa using yes) _ (List.mem_map_of_mem hx)
  | _ => exact A.one_value hK (List.mem_singleton.1 hx ▸ yes)

theorem acceptStep {π : List Sequent} (hr : 4 ≤ r) (step : Inference π Γ)
    (t : Tracks D Γ) (old : ∀ Δ ∈ π, Tracks D Δ)
    (ok : ∀ Δ ∈ π, A.Accepts (Δ.map flat)) : A.Accepts (Γ.map flat) := by
  intro K hK no
  rcases step with ⟨p, hp, hn⟩|⟨Δ,hΔ,sub⟩|⟨l,hl,pre⟩|⟨l,hl,a,ha,Δ,hΔ,sub⟩|⟨a,⟨Δ,hΔ,sub⟩,Θ,hΘ,sub'⟩
  · obtain ⟨K,hK,-,none,dec⟩ := A.ask_about hr t.line hK no [.lit (p,true)]
    rcases dec _ (.head _) with h|h
    · exact none _ (List.mem_map_of_mem hp) (by simpa [flat] using h)
    · exact none _ (List.mem_map_of_mem hn) (by simpa [flat] using h)
  · obtain ⟨K,hK,-,none,dec⟩ := A.ask_about hr t.line hK no [query Δ]
    obtain ⟨x,hx,h⟩ := (ok _ hΔ).member (old _ hΔ).line hK (dec _ (.head _))
    exact none x (List.map_subset flat sub hx) h
  · obtain ⟨K,hK,no,none,dec⟩ := A.ask_about hr t.line hK no [flat (.conj l)]
    have bad := (dec _ (.head _)).resolve_left (none _ (List.mem_map_of_mem hl))
    have dl := t.neg _ hl
    rw [flat, LK.Formula.neg_and] at bad dl
    obtain ⟨_,hxm,blame⟩ := A.or_true hK dl bad
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 hxm
    obtain ⟨_,hm,hpart⟩ := List.mem_flatMap.1 hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hm
    obtain ⟨Δ,hΔ,sub⟩ := pre a ha
    obtain ⟨K,hK,kept,dec⟩ := A.move hK [_,x.neg] [query Δ]
      (List.forall_mem_cons.2 ⟨no,List.forall_mem_singleton.2 blame⟩) (by simp; omega)
    obtain ⟨had,yes⟩ := forces A (old _ hΔ) (ok _ hΔ) hK (dec _ (.head _))
      (A.or_false hK t.line (kept _ (.head _))) sub
    exact trueAnd A hK ((old _ hΔ).neg _ had) yes hpart (kept _ (.tail _ (.head _)))
  · obtain ⟨K,hK,-,none,dec⟩ := A.ask_about hr t.line hK no [flat (.disj l),query Δ]
    have bad := (dec _ (.head _)).resolve_left (none _ (List.mem_map_of_mem hl))
    obtain ⟨had,yes⟩ := forces A (old _ hΔ) (ok _ hΔ) hK (dec _ (.tail _ (.head _))) none sub
    obtain ⟨x,hx,h⟩ := trueOr A hK ((old _ hΔ).pos _ had) yes
    have dl := t.pos _ hl
    rw [flat] at bad dl
    exact A.or_false hK dl bad x (List.mem_flatMap.2 ⟨_,List.mem_map_of_mem ha,hx⟩) h
  · obtain ⟨K,hK,-,none,dec⟩ := A.ask_about hr t.line hK no [query Δ,query Θ]
    have yes := (forces A (old _ hΔ) (ok _ hΔ) hK (dec _ (.head _)) none sub).2
    have neg := (forces A (old _ hΘ) (ok _ hΘ) hK (dec _ (.tail _ (.head _))) none sub').2
    exact A.one_value hK yes (flatNeg a ▸ neg)

theorem acceptProof {π : List Sequent} (hr : 4 ≤ r) (der : IsDerivation π)
    (tr : ∀ Γ ∈ π, Tracks D Γ) : ∀ Γ ∈ π, A.Accepts (Γ.map flat) := by
  induction π with
  | nil => simp
  | cons Γ π ih =>
    rw [IsDerivation] at der
    rw [List.forall_mem_cons] at tr
    have ok := ih der.1 tr.2
    exact List.forall_mem_cons.2 ⟨acceptStep A hr der.2 tr.1 tr.2 ok,ok⟩

theorem blockFalse (hr : 4 ≤ r) (bottom : ∀ C : Cl, C.length ≤ 3 → D (.or (C.map .lit)))
    {C : Cl} (hC : C ∈ Φ) (w : ∃ a b c, C = [a,b,c]) (hK : A.Shows K) : flat (block C) ∉ K := by
  have len : C.length ≤ 3 := by obtain ⟨a,b,c,rfl⟩ := w; exact le_rfl
  have eq : flat (block C) = (LK.Formula.or (C.map .lit)).neg := by
    obtain ⟨a,b,c,rfl⟩ := w
    simp [block,litOf,flat,ands,negate]
  rw [eq]
  intro h
  obtain ⟨K,hK,-,none,dec⟩ := A.ask_about hr (bottom C len) hK h (C.map .lit) (by simpa using len)
  obtain ⟨l,hl,safe⟩ := A.safe hK hC
  exact (dec _ (List.mem_map_of_mem hl)).elim (none _ (List.mem_map_of_mem hl)) safe

theorem targetFalse (hr : 4 ≤ r) (bottom : ∀ C : Cl, C.length ≤ 3 → D (.or (C.map .lit)))
    {Ψ : Cs} {m} (s : Ψ ⊆ Φ) (w : triples Ψ) (t : Tracks D [target Ψ m])
    (ok : A.Accepts ([target Ψ m].map flat)) : False := by
  obtain ⟨K,hK⟩ := A.start
  obtain ⟨K,hK,-,dec⟩ := A.move hK [] [query [target Ψ m]] (by simp) (by simp; omega)
  have yes : flat (target Ψ m) ∈ K := ok.head t.line hK (dec _ (.head _)) (by simp)
  have dt := t.pos _ (.head _)
  rw [target, flat] at yes dt
  obtain ⟨x,hx,y⟩ := A.or_true hK dt yes
  obtain ⟨_,hm,hpart⟩ := List.mem_flatMap.1 hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hm
  rcases List.mem_append.1 ha with h|h
  · obtain ⟨C,hC,rfl⟩ := List.mem_map.1 h
    have same : x = flat (block C) := by
      simpa only [block,flat,ors,List.mem_singleton] using hpart
    exact blockFalse A hr bottom (s hC) (w C hC) hK (same ▸ y)
  · obtain rfl := (List.mem_replicate.1 h).2
    simp [flat,ors] at hpart
end

theorem lower {Φ Ψ : Cs} {n d m} (hn : 3 ≤ n) (hard : Defensible Φ (d+1) n (2^(n+1)) (4*n))
    (s : Ψ ⊆ Φ) (w : triples Ψ) {π} (ok : IsFdProof d π (target Ψ m)) :
    2^(n+1) ≤ 3 * proofSize π := by
  by_contra! small
  obtain ⟨A⟩ := hard (π.flatMap tests) ((testBound ok.2.1).trans small.le)
    (List.forall_mem_flatMap.2 fun Γ hΓ => testDepth n (ok.2.2 Γ hΓ))
  have tr : ∀ Γ ∈ π, Tracks (fun f => f ∈ π.flatMap tests ∨ LK.DepthFanIn 0 n f) Γ :=
    fun Γ hΓ => tracks fun f hf => .inl (List.mem_flatMap.2 ⟨_,hΓ,hf⟩)
  have mem : [target Ψ m] ∈ π := List.mem_of_mem_head? (by rw [ok.1]; simp)
  exact targetFalse A (by omega) (fun C hC => .inr (.bottomOr (hC.trans hn))) s w (tr _ mem)
    (acceptProof A (by omega) ok.2.1 tr _ mem)


/-! ## Choosing the parameters and comparing sizes -/

theorem number (τ : ThreeCNF) : ∃ (name : τ.Var → ℕ) (Φ : Cs), τ.Renamed name Φ := by
  obtain ⟨m,⟨f⟩⟩ := Finite.exists_equiv_fin τ.Var
  let name := fun a => (f a).val
  refine ⟨name, τ.toCNF.map (fun C => C.map fun l => (name l.1, l.2)),
    fun _ _ h => f.injective (Fin.ext h), fun C => ?_⟩
  rw [List.mem_map]
  constructor
  · rintro ⟨D,hD,h⟩
    obtain ⟨c,rfl⟩ := ThreeCNF.mem_toCNF.1 hD
    exact ⟨c,h⟩
  · rintro ⟨c,h⟩
    exact ⟨_,τ.clause_mem c,h⟩

theorem instances (d : ℕ) (hd : 2 ≤ d) :
    ∃ e : ℕ, 0 < e ∧ ∀ n : ℕ, 16 ≤ n →
      ∃ T : Formula, T.depth ≤ 2 ∧ n ≤ T.size ∧ T.size ≤ n ^ (e + 1) ∧
        (∃ π, IsFdProof (d+1) π T ∧ proofSize π ≤ T.size ^ (e + 3)) ∧
        (∀ π, IsFdProof d π T → 2^(n+1) ≤ 3 * proofSize π) := by
  obtain ⟨c,easy⟩ := upper_bound
  let e := c * (d+1) + 1
  refine ⟨e, Nat.succ_pos _, fun n hn => ?_⟩
  obtain ⟨name,Φ,named⟩ := number (separating d n n)
  obtain ⟨ls,r,small⟩ := easy d n n (by omega) (by omega) le_rfl name Φ named
  have hard := separating_defensible (by omega) (by omega) le_rfl named
  obtain ⟨Ψ,s,short,der⟩ := restrictSteps r.derivation
  have w : triples Ψ := by
    intro C hC
    obtain ⟨x,rfl⟩ := (named.mem_iff _).1 (s hC)
    exact ⟨_,_,_,rfl⟩
  have r' : LK.Refutation (LK.Depth (d+1)) Ψ ls :=
    ⟨der,r.empty,fun Γ hΓ a ha => (r.allowed Γ hΓ a ha).depth⟩
  have hls : LK.size ls ≤ n ^ e :=
    small.trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  let T := target Ψ n
  have eq : T.size = 1 + (Ψ.length * 4 + n) := szTarget w _
  have large : n ≤ T.size := by omega
  have ne : n ≤ n ^ e := Nat.le_self_pow (Nat.succ_ne_zero _) _
  refine ⟨T, dpTarget _ _, large, ?_, ?_, fun π p => lower (by omega) hard s w p⟩
  · have le := short.trans ((LK.length_le_size ls).trans hls)
    rw [pow_succ]
    have big := Nat.mul_le_mul_left (n ^ e) hn
    omega
  · obtain ⟨π,p,hp⟩ := upper (m := n) (by omega) w r'
    refine ⟨π,p,hp.trans ?_⟩
    change (LK.size ls + 1) * (2 * T.size + 16) ≤ T.size ^ (e + 3)
    have h₁ : LK.size ls + 1 ≤ T.size ^ (e+1) := by
      have := hls.trans (Nat.pow_le_pow_left large e)
      exact Nat.succ_le_of_lt (this.trans_lt (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)))
    have h₂ : 2 * T.size + 16 ≤ T.size ^ 2 := by nlinarith
    rw [show e + 3 = (e+1)+2 from rfl, pow_add]
    exact Nat.mul_le_mul h₁ h₂

theorem quasi {x z e : ℕ} (hx : 0 < x) (log : 2^e ≤ x) (hz : z ≤ x^e) :
    (z : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (x : ℝ) ^ (2 : ℝ)) := by
  have pos : (0 : ℝ) < x := by exact_mod_cast hx
  have bound : (e : ℝ) ≤ Real.logb 2 x := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) pos, Real.rpow_natCast]
    exact_mod_cast log
  have nn : 0 ≤ Real.logb 2 x := (Nat.cast_nonneg e).trans bound
  calc
    (z : ℝ) ≤ (x : ℝ) ^ e := by exact_mod_cast hz
    _ = (2 : ℝ) ^ (Real.logb 2 x * (e : ℝ)) := by
      rw [Real.rpow_mul_natCast (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) pos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      rw [Real.rpow_two, sq]
      exact mul_le_mul_of_nonneg_left bound nn)

theorem expo {x z e j : ℕ} (hj : 2 ≤ j) (he : 0 < e) (hx : x ≤ (j^2)^e)
    (hz : 2 ^ (j^2+1) ≤ 3 * z) :
    (2 : ℝ) ^ ((x : ℝ) ^ ((↑(2*e : ℕ) : ℝ)⁻¹)) ≤ z := by
  have le : (x : ℝ) ^ ((↑(2*e : ℕ) : ℝ)⁻¹) ≤ j := by
    rw [Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by positivity),
      Real.rpow_natCast, pow_mul]
    exact_mod_cast hx
  have big : 2^j ≤ z := by
    have h : 2^(j+2) ≤ 2^(j^2+1) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    rw [pow_add] at h
    omega
  calc
    _ ≤ (2 : ℝ) ^ (j : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) le
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast big

end Transfer

open OMA.S_opg_f_d_versus_f_d_1
theorem OMA.solution : type_of% @OMA.S_opg_f_d_versus_f_d_1.main := by
  refine ⟨2, fun d hd => ?_⟩
  obtain ⟨e,he,fam⟩ := Transfer.instances d hd
  let j (i : ℕ) := i + 2^(e+3) + 16
  have hi (i : ℕ) : i + 2^(e+3) + 16 ≤ j i ^ 2 := Nat.le_self_pow (by decide) _
  have hj (i : ℕ) : 16 ≤ j i := Nat.le_add_left _ _
  choose τ hτ using fun i => fam (j i ^ 2) ((hj i).trans (hi i))
  refine ⟨τ, ?_, fun i => (hτ i).1,
    fun i => (Nat.le_add_right i (2^(e+3))).trans ((Nat.le_add_right _ 16).trans ((hi i).trans (hτ i).2.1)),
    ⟨2, Filter.Eventually.of_forall ?_⟩, ⟨((↑(2*(e+1) : ℕ) : ℝ)⁻¹), by positivity,
    Filter.Eventually.of_forall ?_⟩⟩
  · intro i v
    obtain ⟨π,p,-⟩ := (hτ i).2.2.2.1
    have mem : [τ i] ∈ π := List.mem_of_mem_head? (by rw [p.1]; simp)
    simpa using Transfer.sound p.2.1 v _ mem
  · intro i
    have big := (hi i).trans (hτ i).2.1
    obtain ⟨π,p,z⟩ := (hτ i).2.2.2.1
    have hx : 0 < (τ i).size := (Nat.succ_pos _).trans_le big
    have hl := (Nat.le_add_left (2^(e+3)) i).trans ((Nat.le_add_right _ 16).trans big)
    exact ⟨π,p,Transfer.quasi hx hl z⟩
  · intro i π p
    exact Transfer.expo (j := j i) (e := e+1) ((show 2 ≤ 16 by decide).trans (hj i)) (Nat.succ_pos _)
      (hτ i).2.2.1 ((hτ i).2.2.2.2 π p)
