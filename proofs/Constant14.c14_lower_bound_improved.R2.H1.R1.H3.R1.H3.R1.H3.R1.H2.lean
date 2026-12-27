import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1_H3_R1
import Mathlib.Tactic
import Mathlib.Util.TermReduce

-- Credit: @aliuyar1234 (four-state proof of Constant14.c14_ge_5.R1.H3, source of the table semantics)
-- Credit: @KevinBigham
-- Credit: @steveDOTdigital (BeaverBound finite-automata BB(3) decider tree from proofs/BusyBeaver.BB_3.lean)
-- Credit: Blanchard et al. (arXiv:2509.12337), BB(5): the search in tree normal form and the deciders whose certificates are checked here

/-!
Five-state, two-symbol Turing machines that start with 1RB: one part of the search tree.

A partial table gives the moves for some pairs of state and scanned symbol: C1 = 0RB means that in state C on symbol 1 the machine writes 0, moves right and
goes to state B. This file covers every machine that extends one of 20 partial tables (about 5.0 million tables in the tree below them). All of them have
A0 = 1RB, B0 = 1RC, C0 = 1LD, and further one of:
- D1 = 1RA, 0LB, 0RB, 1LB, 1RB, 0LC, 0RC, 1LC, 1RC, 0LD, 0RD, 1LD, 1RD, 0LE or 0RE
- D1 = 1LE, E1 = 0LA, 0RA, 1LA, 1RA or 0LB

Claim: if such a machine is still running after the number of steps in the hypothesis and extends none of the exceptions named there, then it has a certificate that it never halts:
finite automata for the two half tapes and a set of configurations that is closed under the moves.

Method. The machine runs on the blank tape until it needs a move that its table does not give; then the table is split by the possible values of that move. A table
is settled in one of these ways:
- its run repeats itself, up to a shift, within 63, 127, 255, 1,023, 4,095 or 8,191 steps (many tables run side by side in one large number);
- its run reaches the only missing move early, so the machine halts there, or it has no halting move at all;
- a pair of small automata, or one automaton for one half of the tape, describes a closed set of configurations;
- a finite graph of blocks of cells is closed under running the table through one block;
- the same with a late step: an accelerated run on tapes stored as runs of equal blocks, with shift rules that are checked too, gives the exact number of steps.
The certificates are computed while the file is read, by programs that need no proof. The kernel checks every one of them, and the theorems below show that these
checks suffice.
-/

namespace BeaverBound
/-- Codes (base 21) of the tables that the general part leaves open: exceptions of the step, and late halters, which are settled at the end. -/
def openC : List ℕ := [8118191086496, 11148859615664, 821675220122, 821417921759, 11147058527312, 7176131901968, 7970158872866]
end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

abbrev Symbol := Fin 2
abbrev Key (n : ℕ) := Fin n × Symbol
abbrev MachineOf (n : ℕ) [NeZero n] := Machine Symbol (Fin n)

structure Move (n : ℕ) where
  state : Fin n
  write : Symbol
  left : Bool
  deriving DecidableEq

structure Position (n : ℕ) where
  state : Fin n
  ls : List Symbol
  head : Symbol
  rs : List Symbol
  deriving DecidableEq

def start (n : ℕ) [NeZero n] : Position n := ⟨0, [], 0, []⟩

def push (a : Symbol) (xs : List Symbol) : List Symbol :=
  if a = 0 ∧ xs = [] then [] else a :: xs

def Position.move (c : Position n) (m : Move n) : Position n :=
  if m.left then ⟨m.state, c.ls.tail, c.ls.headI, push m.write c.rs⟩
  else ⟨m.state, push m.write c.ls, c.rs.headI, c.rs.tail⟩

def Move.flip (m : Move n) : Move n := { m with left := !m.left }

def Position.flip (c : Position n) : Position n := ⟨c.state, c.rs, c.head, c.ls⟩

theorem mk_push (a : Symbol) (xs : List Symbol) :
    ListBlank.mk (push a xs) = (ListBlank.mk xs).cons a := by
  unfold push
  split
  · rename_i h
    rcases h with ⟨rfl, rfl⟩
    exact (ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))).symm
  · exact (ListBlank.cons_mk a xs).symm

def Position.view [NeZero n] (c : Position n) : Cfg Symbol (Fin n) :=
  ⟨some c.state, ⟨c.head, ListBlank.mk c.ls, ListBlank.mk c.rs⟩⟩

theorem view_start (n : ℕ) [NeZero n] : (start n).view = Machine.init [] := rfl

def Move.command (m : Move n) : Option (Option (Fin n) × Stmt Symbol) :=
  some (some m.state, Stmt.write m.write (if m.left then Dir.left else Dir.right))

def ongoing [NeZero n] (M : MachineOf n) (k : Key n) : Option (Move n) :=
  match M k.1 k.2 with
  | some (some q, ⟨b, .left⟩) => some ⟨q, b, true⟩
  | some (some q, ⟨b, .right⟩) => some ⟨q, b, false⟩
  | _ => none

theorem ongoing_command [NeZero n] (M : MachineOf n) (k : Key n) (m : Move n)
    (h : ongoing M k = some m) : M k.1 k.2 = m.command := by
  rcases m with ⟨q, a, d⟩
  unfold ongoing at h
  split at h <;> simp_all [Move.command, Move.mk.injEq]

theorem step_move [NeZero n] (M : MachineOf n) (c : Position n) (m : Move n)
    (h : ongoing M (c.state, c.head) = some m) :
    M.step c.view = some (c.move m).view := by
  have he := ongoing_command M (c.state, c.head) m h
  change M c.state c.head = m.command at he
  cases m with
  | mk q a d =>
    cases d <;> simp [Position.view, Machine.step, he, Move.command, Position.move,
      Tape.write, Tape.move, mk_push]

theorem step_stop [NeZero n] (M : MachineOf n) (c : Position n)
    (h : ongoing M (c.state, c.head) = none) : M.HaltsAfter c.view 1 := by
  unfold ongoing at h
  split at h
  all_goals try contradiction
  cases hc : M c.state c.head with
  | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
  | some pair =>
    obtain ⟨q, b, d⟩ := pair
    cases q with
    | none => simp [Machine.HaltsAfter, Machine.multiStep_succ, Position.view, Machine.step, hc]
    | some q => cases d <;> simp_all

theorem multi_succ_front [NeZero n] (M : MachineOf n) (c : Cfg Symbol (Fin n)) (k : ℕ) :
    M.multiStep c (k+1) = (M.step c).bind (fun c' => M.multiStep c' k) := by
  induction k with
  | zero => rw [Machine.multiStep_one]; cases M.step c <;> rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, ih]
    cases h : M.step c with
    | none => rfl
    | some d => simp [Machine.multiStep_succ]

abbrev Program (n : ℕ) := List (Key n × Move n)

def Program.get : Program n → Key n → Option (Move n)
  | [], _ => none
  | (a, m) :: rest, k => if k = a then some m else Program.get rest k

def Program.flip (tb : Program n) : Program n := tb.map fun (k, m) => (k, m.flip)

theorem get_flip (tb : Program n) (k : Key n) : tb.flip.get k = (tb.get k).map Move.flip := by
  induction tb with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k', m⟩ := x
    by_cases h : k = k' <;> simp [Program.flip, Program.get, h] at ih ⊢
    exact ih

def Matches [NeZero n] (M : MachineOf n) (tb : Program n) : Prop :=
  ∀ k m, tb.get k = some m → ongoing M k = some m

theorem matches_add [NeZero n] {M : MachineOf n} {tb : Program n} {k : Key n} {m : Move n}
    (hm : Matches M tb) (h : ongoing M k = some m) : Matches M ((k, m) :: tb) := by
  intro k' m' hh
  by_cases e : k' = k
  · subst k'
    simp [Program.get] at hh
    simpa [← hh] using h
  · apply hm k' m'
    simpa [Program.get, e] using hh

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

structure TapeDFA where
  extraStates : ℕ
  code : ℕ

abbrev TapeDFA.size (D : TapeDFA) : ℕ := D.extraStates + 1

def TapeDFA.next (D : TapeDFA) (a : Symbol) (l : Fin D.size) : Fin D.size :=
  ⟨(D.code * D.size / D.size ^ (2 * l.val + a.val)) % D.size,
    Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem TapeDFA.blank (D : TapeDFA) : D.next 0 0 = 0 := by
  apply Fin.ext
  simp [TapeDFA.next]

structure Certificate (n : ℕ) where
  mirror : Bool
  dfa : TapeDFA
  edges : ℕ
  blankReach : ℕ

abbrev Node (cert : Certificate n) := Option (Fin n × Fin cert.dfa.size)

def nodeId (cert : Certificate n) : Node cert → ℕ
  | none => n * cert.dfa.size
  | some (q, l) => q.val * cert.dfa.size + l.val

def Certificate.edge (cert : Certificate n) (p : Node cert) (a : Symbol)
    (q : Node cert) : Bool :=
  match p with
  | none => q.isNone
  | some _ => decide (cert.edges / 2^((2 * nodeId cert p + a.val) *
      (n * cert.dfa.size + 1) + nodeId cert q) % 2 = 1)

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

def firstMissing (tb : Program n) : ℕ → Position n → Option (Key n)
  | 0, _ => none
  | fuel + 1, c =>
    match tb.get (c.state, c.head) with
    | none => some (c.state, c.head)
    | some m => firstMissing tb fuel (c.move m)

theorem firstMissing_stops [NeZero n] {M : MachineOf n} {tb : Program n}
    (hm : Matches M tb) (fuel : ℕ) (c : Position n) {k : Key n}
    (h : firstMissing tb fuel c = some k) (halt : ongoing M k = none) : M.HaltsAfter c.view fuel := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases ht : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, ht] at h
      subst k
      exact Machine.multiStep_eq_none_mono (step_stop M c halt) (by omega)
    | some m =>
      have htail : firstMissing tb fuel (c.move m) = some k := by
        simpa [firstMissing, ht] using h
      unfold Machine.HaltsAfter
      rw [multi_succ_front, step_move M c m (hm _ _ ht), Option.bind_some]
      exact ih _ htail

def holes (tb : Program n) : Finset (Key n) :=
  Finset.univ.filter fun k => tb.get k = none

theorem missing_is_hole {tb : Program n} {c : Position n} {k : Key n} {fuel : ℕ}
    (h : firstMissing tb fuel c = some k) : k ∈ holes tb := by
  induction fuel generalizing c with
  | zero => simp [firstMissing] at h
  | succ fuel ih =>
    cases he : tb.get (c.state, c.head) with
    | none =>
      simp [firstMissing, he] at h
      subst k
      simp [holes, he]
    | some m =>
      exact ih (by simpa [firstMissing, he] using h)

theorem holes_add (tb : Program n) (k : Key n) (m : Move n) :
    holes ((k, m) :: tb) = (holes tb).erase k := by
  ext k'
  simp only [holes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  rw [Program.get]
  by_cases e : k' = k <;> simp [e]

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

section Symmetry

variable {n : ℕ} [NeZero n]

def orient (mirror : Bool) (d : Dir) : Dir :=
  if mirror then match d with
  | .left => .right
  | .right => .left
  else d

def orientTape (mirror : Bool) (t : Tape Symbol) : Tape Symbol :=
  if mirror then ⟨t.head, t.right, t.left⟩ else t

def orientCfg (e : Fin n ≃ Fin n) (mirror : Bool) (c : Cfg Symbol (Fin n)) : Cfg Symbol (Fin n) :=
  ⟨c.q.map e, orientTape mirror c.tape⟩

def reindex (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool) : MachineOf n :=
  fun q a => (M (e.symm q) a).map fun (s, b) => (s.map e, ⟨b.symbol, orient mirror b.dir⟩)

theorem reindex_step (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) : (reindex M e mirror).step (orientCfg e mirror c) =
      (M.step c).map (orientCfg e mirror) := by
  obtain ⟨q, ⟨a, l, r⟩⟩ := c
  cases q with
  | none => rfl
  | some p =>
    cases mirror <;>
      simp only [Machine.step, orientCfg, orientTape, Bool.false_eq_true, if_false, if_true,
        Option.map_some, reindex, Equiv.symm_apply_apply]
    all_goals
      cases h : M p a with
      | none => rfl
      | some entry =>
        rcases entry with ⟨p', b, d⟩
        cases d <;> rfl

theorem reindex_init (e : Fin n ≃ Fin n) (h0 : e 0 = 0) (mirror : Bool) :
    orientCfg e mirror (Machine.init []) = Machine.init [] := by
  cases mirror <;> simpa [orientCfg, orientTape, Machine.init, Tape.mk₁, Tape.mk₂, Tape.mk']
    using h0

theorem reindex_multi (M : MachineOf n) (e : Fin n ≃ Fin n) (mirror : Bool)
    (c : Cfg Symbol (Fin n)) (k : ℕ) :
    (reindex M e mirror).multiStep (orientCfg e mirror c) k =
      (M.multiStep c k).map (orientCfg e mirror) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Machine.multiStep_succ, Machine.multiStep_succ, ih]
    cases he : M.multiStep c k with
    | none => rfl
    | some c' => exact reindex_step M e mirror c'

theorem reindex_haltsAfter (M : MachineOf n) (e : Fin n ≃ Fin n) (h0 : e 0 = 0)
    (mirror : Bool) (k : ℕ) : (reindex M e mirror).HaltsAfter (Machine.init []) k ↔
      M.HaltsAfter (Machine.init []) k := by
  unfold Machine.HaltsAfter
  conv_lhs => rw [← reindex_init e h0 mirror, reindex_multi]
  exact Option.map_eq_none_iff

end Symmetry

end BeaverBound


/-! What a leaf file needs instead of the ZFC core: a `BeaverBound` certificate that passes its checks gives the
finite two-sided automaton certificate of the slice hypotheses. Uses only the `BeaverBound` part of the core
(`Program`, `Matches`, `Certificate`, `firstMissing_stops`, `get_flip`). No set theory. -/

namespace BeaverBound

open Turing Turing.BusyBeaver

/-- The slice conclusion for a machine that starts in state 0. -/
def RegCert {n : ℕ} [NeZero n] (P : MachineOf n) : Prop :=
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin n → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))

/-- The same for a partial table. -/
def TabReg {n : ℕ} [NeZero n] (tb : Program n) : Prop :=
  ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin n → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S 0 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ m, tb.get (q, a) = some m ∧
      (m.left = false ∧ (∀ a' r', g a' r' = r → S m.state a' (f m.write l) r') ∨
       m.left = true ∧ ∀ a' l', f a' l' = l → S m.state a' l' (g m.write r))

theorem regCert_of_tab {n : ℕ} [NeZero n] {M : MachineOf n} {tb : Program n} (hm : Matches M tb)
    (h : TabReg tb) : RegCert M := by
  obtain ⟨L, R, iL, iR, l₀, r₀, f, g, S, hf, hg, h0, hS⟩ := h
  refine ⟨L, R, iL, iR, l₀, r₀, f, g, S, hf, hg, h0, fun q a l r hq => ?_⟩
  obtain ⟨⟨t, b, left⟩, hget, h | h⟩ := hS q a l r hq
  · obtain ⟨rfl, h⟩ := h
    exact ⟨t, b, Or.inl ⟨ongoing_command M _ _ (hm _ _ hget), h⟩⟩
  · obtain ⟨rfl, h⟩ := h
    exact ⟨t, b, Or.inr ⟨ongoing_command M _ _ (hm _ _ hget), h⟩⟩

theorem tabReg_flip {n : ℕ} [NeZero n] {tb : Program n} (h : TabReg tb.flip) : TabReg tb := by
  obtain ⟨L, R, iL, iR, l₀, r₀, f, g, S, hf, hg, h0, hS⟩ := h
  refine ⟨R, L, iR, iL, r₀, l₀, g, f, fun q a l r => S q a r l, hg, hf, h0, fun q a l r hq => ?_⟩
  obtain ⟨m', hget, h⟩ := hS q a r l hq
  rw [get_flip] at hget
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp hget
  refine ⟨m, hm, ?_⟩
  rcases m with ⟨t, b, left⟩
  cases left
  · exact Or.inl ⟨rfl, by simpa [Move.flip] using h⟩
  · exact Or.inr ⟨rfl, by simpa [Move.flip] using h⟩

/-- A table without missing entries. -/
theorem tabReg_full {n : ℕ} [NeZero n] {tb : Program n} (h : (holes tb).card = 0) : TabReg tb := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, (), (), fun _ _ => (), fun _ _ => (), fun _ _ _ _ => True,
    rfl, rfl, trivial, fun q a _ _ _ => ?_⟩
  have hne : tb.get (q, a) ≠ none := by
    intro hnone
    have hmem : (q, a) ∈ holes tb := by simp [holes, hnone]
    have := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp hne
  refine ⟨m, hm, ?_⟩
  cases h : m.left
  · exact Or.inl ⟨rfl, fun _ _ _ => trivial⟩
  · exact Or.inr ⟨rfl, fun _ _ _ => trivial⟩

/-! The search layer with this conclusion, in place of `Upper`, `TreeBound` and `branch_bound`. -/

/-- `M` extends the table with code `c`: digit `2 q + a` in base 21 is 0 for a missing entry, or 1 + the entry. -/
def FitsC {n : ℕ} [NeZero n] (c : ℕ) (M : MachineOf n) : Prop :=
  ∀ (q : Fin n) (a : Fin 2) (x : ℕ), c / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
    M q a = some (some (Fin.ofNat n (x / 4)), Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))

/-- Up to the names of the states, `M` extends a table of the list of exceptions. -/
def Excused {n : ℕ} [NeZero n] (M : MachineOf n) : Prop :=
  ∃ e : Fin n ≃ Fin n, e 0 = 0 ∧ ∃ c ∈ openC, FitsC c (reindex M e false)

def UpperR {n : ℕ} [NeZero n] (M : MachineOf n) (limit : ℕ) : Prop :=
  M.HaltsAfter (Machine.init []) limit ∨ RegCert M ∨ Excused M

abbrev TreeR {n : ℕ} [NeZero n] (limit : ℕ) (tb : Program n) : Prop :=
  ∀ M : MachineOf n, Matches M tb → UpperR M limit

theorem branchR {n : ℕ} [NeZero n] {limit : ℕ} {tb : Program n} {k : Key n}
    (h : firstMissing tb limit (start n) = some k)
    (children : ∀ m, TreeR limit ((k, m) :: tb)) : TreeR limit tb := by
  intro M hm
  cases hs : ongoing M k with
  | none =>
    left
    simpa only [view_start] using firstMissing_stops hm limit (start n) h hs
  | some m => exact children m M (matches_add hm hs)

theorem treeR_of_tab {n : ℕ} [NeZero n] {limit : ℕ} {tb : Program n} (h : TabReg tb) : TreeR limit tb :=
  fun _ hm => Or.inr (Or.inl (regCert_of_tab hm h))

end BeaverBound

/-! Numeric runs of a partial five-state table: tape halves as binary numbers, with a counter of left moves. -/

namespace BB5.Sem
open BeaverBound

/-- Every machine that extends the table halts in time or has a finite certificate. The limit leaves room for four
blank-writing first moves. -/
abbrev TB (tb : Program 5) : Prop := TreeR (n := 5) 47176865 tb

structure NC where
  q : Fin 5
  a : Symbol
  l : ℕ
  r : ℕ
  c : ℕ

def bit (n : ℕ) : Symbol := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

def mv (m : Move 5) (c : NC) : NC :=
  if m.left then ⟨m.state, bit c.l, c.l / 2, 2 * c.r + m.write.val, c.c + 1⟩
  else ⟨m.state, bit c.r, 2 * c.l + m.write.val, c.r / 2, c.c⟩

def nst (tb : Program 5) (c : NC) : Option NC := (tb.get (c.q, c.a)).map fun m => mv m c

def nrun (tb : Program 5) : ℕ → NC → Option NC
  | 0, c => some c
  | n+1, c => (nst tb c).bind (nrun tb n)

def nstart : NC := ⟨0, 0, 0, 0, 0⟩

theorem nrun_add (tb : Program 5) (i p : ℕ) (c : NC) :
    nrun tb (i+p) c = (nrun tb i c).bind (nrun tb p) := by
  induction i generalizing c with
  | zero => simp [nrun]
  | succ i ih =>
    rw [show i+1+p = (i+p)+1 by omega, nrun, nrun, Option.bind_assoc]
    congr 1
    funext d
    exact ih d

theorem nrun_succ (tb : Program 5) (i : ℕ) (c : NC) :
    nrun tb (i+1) c = (nrun tb i c).bind (nst tb) := by
  rw [nrun_add]
  congr 1
  funext d
  simp [nrun]

/-- Canonical digit list of a tape half, nearest cell first. -/
def canon (n : ℕ) : List Symbol := (Nat.digits 2 n).map bit

theorem canon_zero : canon 0 = [] := by simp [canon]

theorem canon_pos {n : ℕ} (h : 0 < n) : canon n = bit n :: canon (n/2) := by
  rw [canon, Nat.digits_def' (by decide) h, List.map_cons, canon]
  congr 1
  apply Fin.ext
  simp [bit]

theorem canon_push (w : Symbol) (n : ℕ) : push w (canon n) = canon (2*n + w.val) := by
  by_cases h : 0 < 2*n + w.val
  · rw [canon_pos h]
    have e1 : bit (2*n + w.val) = w := by
      apply Fin.ext
      have := w.isLt
      simp only [bit]
      omega
    have e2 : (2*n + w.val)/2 = n := by have := w.isLt; omega
    rw [e1, e2, push, if_neg]
    rintro ⟨rfl, hn⟩
    have : 0 < n := by simpa using h
    rw [canon_pos this] at hn
    cases hn
  · have hn : n = 0 := by omega
    have hw : w = 0 := Fin.ext (by have : w.val = 0 := by omega
                                   simpa using this)
    subst hn hw
    simp [canon_zero, push]

theorem canon_head (n : ℕ) : (canon n).headI = bit n := by
  by_cases h : 0 < n
  · rw [canon_pos h]; rfl
  · have : n = 0 := by omega
    subst this
    rw [canon_zero]; rfl

theorem canon_tail (n : ℕ) : (canon n).tail = canon (n/2) := by
  by_cases h : 0 < n
  · rw [canon_pos h]; rfl
  · have : n = 0 := by omega
    subst this
    simp [canon_zero]

/-! ### Halting side -/

def posOf (c : NC) : Position 5 := ⟨c.q, canon c.l, c.a, canon c.r⟩

theorem posOf_mv (m : Move 5) (c : NC) : (posOf c).move m = posOf (mv m c) := by
  unfold Position.move mv posOf
  cases m.left <;> simp [canon_push, canon_head, canon_tail]

theorem posOf_start : posOf nstart = start 5 := by
  simp [posOf, nstart, start, canon_zero]

theorem missing_of_none {tb : Program 5} (T : ℕ) (c : NC) (h : nrun tb T c = none) :
    ∃ k, firstMissing tb T (posOf c) = some k := by
  induction T generalizing c with
  | zero => simp [nrun] at h
  | succ T ih =>
    rw [firstMissing]
    cases e : tb.get ((posOf c).state, (posOf c).head) with
    | none => exact ⟨_, rfl⟩
    | some m =>
      have e' : tb.get (c.q, c.a) = some m := e
      rw [nrun, nst, e', Option.map_some, Option.bind_some] at h
      obtain ⟨k, hk⟩ := ih _ h
      exact ⟨k, by simpa [posOf_mv] using hk⟩

/-- If the extended table visits the new key, the old table has it as its first missing entry. -/
theorem missing_of_visit {tb : Program 5} {h : Key 5} {m : Move 5} (hole : tb.get h = none)
    (j : ℕ) (c d : NC) (run : nrun ((h, m) :: tb) j c = some d) (at_h : (d.q, d.a) = h) :
    firstMissing tb (j+1) (posOf c) = some h := by
  induction j generalizing c with
  | zero =>
    have : c = d := by simpa [nrun] using run
    subst this
    have e : tb.get ((posOf c).state, (posOf c).head) = none := by
      change tb.get (c.q, c.a) = none
      rw [at_h, hole]
    rw [firstMissing, e]
    exact congrArg some at_h
  | succ j ih =>
    by_cases hc : (c.q, c.a) = h
    · have e : tb.get ((posOf c).state, (posOf c).head) = none := by
        change tb.get (c.q, c.a) = none
        rw [hc, hole]
      rw [firstMissing, e]
      exact congrArg some hc
    · have e : Program.get ((h, m) :: tb) (c.q, c.a) = tb.get (c.q, c.a) := by
        simp [Program.get, hc]
      rw [nrun, nst, e] at run
      cases g : tb.get (c.q, c.a) with
      | none => simp [g] at run
      | some m' =>
        rw [g, Option.map_some, Option.bind_some] at run
        have := ih _ run
        have g' : tb.get ((posOf c).state, (posOf c).head) = some m' := g
        rw [firstMissing, g']
        simpa [posOf_mv] using this

theorem firstMissing_mono {tb : Program 5} {T U : ℕ} (hTU : T ≤ U) (p : Position 5) {k : Key 5}
    (h : firstMissing tb T p = some k) : firstMissing tb U p = some k := by
  induction T generalizing U p with
  | zero => simp [firstMissing] at h
  | succ T ih =>
    obtain ⟨V, rfl⟩ : ∃ V, U = V+1 := ⟨U-1, by omega⟩
    rw [firstMissing] at h ⊢
    cases e : tb.get (p.state, p.head) with
    | none => simpa [e] using h
    | some m =>
      rw [e] at h
      exact ih (by omega) _ h

theorem full_table {tb : Program 5} (h : (holes tb).card = 0) : TB tb :=
  treeR_of_tab (tabReg_full h)

/-- With at most one open entry it is enough that the run gets stuck. -/
theorem stuck_sound {tb : Program 5} (cap : (holes tb).card ≤ 1) {T : ℕ} (hT : T ≤ 47176865)
    (h : nrun tb T nstart = none) : TB tb := by
  obtain ⟨k, hk⟩ := missing_of_none T nstart h
  rw [posOf_start] at hk
  have hk' := firstMissing_mono hT _ hk
  refine branchR hk' fun m => full_table ?_
  rw [holes_add, Finset.card_erase_of_mem (missing_is_hole hk)]
  omega

/-! ### Loops -/

theorem count_mono {tb : Program 5} (p : ℕ) (c d : NC) (h : nrun tb p c = some d) : c.c ≤ d.c := by
  induction p generalizing c with
  | zero => have : c = d := by simpa [nrun] using h
            subst this; exact le_rfl
  | succ p ih =>
    rw [nrun, nst] at h
    cases e : tb.get (c.q, c.a) with
    | none => simp [e] at h
    | some m =>
      rw [e, Option.map_some, Option.bind_some] at h
      refine le_trans ?_ (ih _ h)
      unfold mv
      split <;> simp

theorem flip_run {tb : Program 5} (p : ℕ) (c d : NC) (k : ℕ) (h : nrun tb p c = some d) :
    ∃ k', nrun tb.flip p ⟨c.q, c.a, c.r, c.l, k⟩ = some ⟨d.q, d.a, d.r, d.l, k'⟩ ∧ k' + d.c = k + c.c + p := by
  induction p generalizing c k with
  | zero =>
    have : c = d := by simpa [nrun] using h
    subst this
    exact ⟨k, rfl, by omega⟩
  | succ p ih =>
    rw [nrun, nst] at h
    cases e : tb.get (c.q, c.a) with
    | none => simp [e] at h
    | some m =>
      rw [e, Option.map_some, Option.bind_some] at h
      cases hl : m.left with
      | false =>
        have hm : mv m c = ⟨m.state, bit c.r, 2*c.l + m.write.val, c.r/2, c.c⟩ := by simp [mv, hl]
        rw [hm] at h
        obtain ⟨k', h1, h2⟩ := ih _ (k+1) h
        refine ⟨k', ?_, by simp only at h2; omega⟩
        rw [nrun, nst, get_flip]
        simp only [e, Option.map_some, Option.bind_some]
        simpa [mv, Move.flip, hl] using h1
      | true =>
        have hm : mv m c = ⟨m.state, bit c.l, c.l/2, 2*c.r + m.write.val, c.c+1⟩ := by simp [mv, hl]
        rw [hm] at h
        obtain ⟨k', h1, h2⟩ := ih _ k h
        refine ⟨k', ?_, by simp only at h2; omega⟩
        rw [nrun, nst, get_flip]
        simp only [e, Option.map_some, Option.bind_some]
        simpa [mv, Move.flip, hl] using h1

open Turing Turing.BusyBeaver


open BeaverBound

theorem mod_two_mul (x P : ℕ) : x % (2 * P) = x % 2 + 2 * (x / 2 % P) := Nat.mod_mul

theorem window_push {n w l : ℕ} (b : ℕ) (hb : b < 2) (h : w % 2 ^ n = l % 2 ^ n) :
    (2 * w + b) % 2 ^ (n + 1) = (2 * l + b) % 2 ^ (n + 1) := by
  rw [pow_succ', mod_two_mul, mod_two_mul, show (2 * w + b) / 2 = w by omega, show (2 * l + b) / 2 = l by omega, h]
  omega

theorem window_pop {n w l a : ℕ} (ha : a < 2) (h : (2 * w + a) % 2 ^ (n + 1) = l % 2 ^ (n + 1)) :
    a = l % 2 ∧ w % 2 ^ n = l / 2 % 2 ^ n := by
  rw [pow_succ', mod_two_mul, mod_two_mul, show (2 * w + a) / 2 = w by omega] at h
  omega

theorem window_weaken {m n w l : ℕ} (hmn : m ≤ n) (h : w % 2 ^ n = l % 2 ^ n) : w % 2 ^ m = l % 2 ^ m := by
  rw [← Nat.mod_mod_of_dvd w (Nat.pow_dvd_pow 2 hmn), h, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hmn)]

theorem run_prefix {tb : Program 5} {c z : NC} : ∀ {p : ℕ}, nrun tb p c = some z → ∀ j ≤ p, ∃ d, nrun tb j c = some d := by
  intro p hz j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [nrun_add] at hz
  cases hd : nrun tb j c with
  | none => rw [hd] at hz; cases hz
  | some d => exact ⟨d, rfl⟩

theorem run_next {tb : Program 5} {c z d : NC} {p j : ℕ} (hz : nrun tb p c = some z) (hj : j < p)
    (hd : nrun tb j c = some d) : ∃ m, tb.get (d.q, d.a) = some m ∧ nrun tb (j + 1) c = some (mv m d) := by
  obtain ⟨e, he⟩ := run_prefix hz (j + 1) hj
  have he' := he
  rw [nrun_succ, hd, Option.bind_some, nst] at he
  obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp he
  exact ⟨m, hm, he'⟩

/-- Left moves are counted by `c`: at most one per step, and never fewer later. -/
theorem run_count {tb : Program 5} {c : NC} : ∀ {j : ℕ} {d : NC}, nrun tb j c = some d → c.c ≤ d.c ∧ d.c ≤ c.c + j := by
  intro j
  induction j with
  | zero => intro d h; obtain rfl : c = d := by simpa [nrun] using h
            exact ⟨le_rfl, le_rfl⟩
  | succ j ih =>
    intro d h
    rw [nrun_succ] at h
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hd
    have := ih he
    unfold mv
    split <;> simp only <;> omega

theorem right_bound {tb : Program 5} {c z : NC} {p : ℕ} (hz : nrun tb p c = some z) :
    ∃ M, ∀ j ≤ p, ∀ d, nrun tb j c = some d → d.r < M := by
  induction p generalizing z with
  | zero =>
    refine ⟨c.r + 1, fun j hj d hd => ?_⟩
    obtain rfl : j = 0 := by omega
    obtain rfl : c = d := by simpa [nrun] using hd
    omega
  | succ p ih =>
    obtain ⟨y, hy⟩ := run_prefix hz p (by omega)
    obtain ⟨M, hM⟩ := ih hy
    refine ⟨M + z.r + 1, fun j hj d hd => ?_⟩
    rcases Nat.lt_or_ge p j with h | h
    · obtain rfl : j = p + 1 := by omega
      obtain rfl : z = d := Option.some.inj (hz.symm.trans hd)
      omega
    · have := hM j h d hd
      omega

theorem loop_tabReg {tb : Program 5} {i p h : ℕ} {s z : NC} (hp : 0 < p)
    (hs : nrun tb i nstart = some s) (hz : nrun tb p s = some z)
    (q : s.q = z.q) (a : s.a = z.a) (r : s.r = z.r) (l : s.l % 2^h = z.l % 2^h)
    (few : z.c - s.c ≤ h) (half : 2 * h ≤ p) : TabReg tb := by
  have hall : nrun tb (i + p) nstart = some z := by rw [nrun_add, hs, Option.bind_some, hz]
  obtain ⟨M, hM⟩ := right_bound hall
  have hM₀ : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (hM 0 (by omega) nstart rfl)
  let H := h + i + p
  have hH : 0 < 2 ^ H := Nat.pow_pos (by decide)
  have hMs : ∀ j ≤ p, ∀ d, nrun tb j s = some d → d.r < M := fun j hj d hd =>
    hM (i + j) (by omega) d (by rw [nrun_add, hs, Option.bind_some, hd])
  have hc := run_count hz
  -- classes met by the run: before the loop, and in one period
  let S : Fin 5 → Fin 2 → Fin (2 ^ H) → Fin (M + 1) → Prop := fun q a w r =>
    (∃ j < i, ∃ d, nrun tb j nstart = some d ∧ d.q = q ∧ d.a = a ∧ d.r = r.val ∧ w.val % 2 ^ (H - j) = d.l % 2 ^ (H - j)) ∨
    ∃ j < p, ∃ d, nrun tb j s = some d ∧ d.q = q ∧ d.a = a ∧ d.r = r.val ∧
      ∃ n, n + 2 * d.c = h + j + 2 * s.c ∧ w.val % 2 ^ n = d.l % 2 ^ n
  -- entering the loop at its first configuration
  have enter : ∀ (w : Fin (2 ^ H)) (x : Fin (M + 1)), s.r = x.val → w.val % 2 ^ h = s.l % 2 ^ h → S s.q s.a w x :=
    fun w x hx hw => Or.inr ⟨0, hp, s, rfl, rfl, rfl, hx, h, by omega, hw⟩
  let f : Fin 2 → Fin (2 ^ H) → Fin (2 ^ H) := fun b w => ⟨(2 * w.val + b.val) % 2 ^ H, Nat.mod_lt _ hH⟩
  let g : Fin 2 → Fin (M + 1) → Fin (M + 1) := fun b x => ⟨min (2 * x.val + b.val) M, by omega⟩
  have bit_eq : ∀ (n : ℕ) (b : Fin 2), b.val = n % 2 → bit n = b := fun n b h => Fin.ext h.symm
  -- one step, for a target that accepts the new window
  have move : ∀ (d : NC) (m : Move 5) (w : Fin (2 ^ H)) (x : Fin (M + 1)) (n : ℕ), d.r = x.val → d.r < M → n ≤ H →
      (m.left = true → 0 < n ∧ (mv m d).r < M) → w.val % 2 ^ n = d.l % 2 ^ n →
      (∀ (w' : Fin (2 ^ H)) (x' : Fin (M + 1)), (mv m d).r = x'.val →
        (∀ k ≤ H, k ≤ (if m.left then n - 1 else n + 1) → w'.val % 2 ^ k = (mv m d).l % 2 ^ k) →
        S (mv m d).q (mv m d).a w' x') →
      (m.left = false ∧ (∀ a' x', g a' x' = x → S m.state a' (f m.write w) x') ∨
       m.left = true ∧ ∀ a' w', f a' w' = w → S m.state a' w' (g m.write x)) := by
    intro d m w x n hx hdM hn hleft hw good
    cases hdir : m.left with
    | false =>
      refine Or.inl ⟨rfl, fun a' x' hx' => ?_⟩
      have hm : mv m d = ⟨m.state, bit d.r, 2 * d.l + m.write.val, d.r / 2, d.c⟩ := by unfold mv; rw [hdir]; rfl
      have h1 : min (2 * x'.val + a'.val) M = x.val := congrArg Fin.val hx'
      have h2 : 2 * x'.val + a'.val = d.r := by omega
      have ha' := a'.isLt
      rw [hm, hdir] at good
      have h3 := good (f m.write w) x' (by simp only; omega) (by
        intro k hkH hk
        simp only [Bool.false_eq_true, if_false] at hk
        change (2 * w.val + m.write.val) % 2 ^ H % 2 ^ k = _
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hkH)]
        exact window_weaken hk (window_push _ m.write.isLt hw))
      simp only at h3
      rwa [bit_eq d.r a' (by omega)] at h3
    | true =>
      refine Or.inr ⟨rfl, fun a' w' hw' => ?_⟩
      obtain ⟨hn0, hrM⟩ := hleft hdir
      have hm : mv m d = ⟨m.state, bit d.l, d.l / 2, 2 * d.r + m.write.val, d.c + 1⟩ := by unfold mv; rw [hdir]; rfl
      rw [hm] at hrM
      simp only at hrM
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have h1 : (2 * w'.val + a'.val) % 2 ^ H = w.val := congrArg Fin.val hw'
      have h2 : (2 * w'.val + a'.val) % 2 ^ (n + 1) = d.l % 2 ^ (n + 1) := by
        rw [← hw, ← h1, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hn)]
      obtain ⟨h3, h4⟩ := window_pop a'.isLt h2
      rw [hm, hdir] at good
      have h5 := good w' (g m.write x) (by change 2 * d.r + m.write.val = min (2 * x.val + m.write.val) M; omega) (by
        intro k _ hk
        simp only [if_true, Nat.add_sub_cancel] at hk
        exact window_weaken hk h4)
      simp only at h5
      rwa [bit_eq d.l a' h3] at h5
  refine ⟨Fin (2 ^ H), Fin (M + 1), inferInstance, inferInstance, ⟨0, hH⟩, ⟨0, by omega⟩, f, g, S,
    Fin.ext (by simp [f]), Fin.ext (by simp [g]), ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · obtain rfl : nstart = s := by simpa [nrun] using hs
      exact enter _ _ rfl rfl
    · exact Or.inl ⟨0, hi, nstart, rfl, rfl, rfl, rfl, rfl⟩
  · rintro q₁ a₁ w x (⟨j, hj, d, hd, rfl, rfl, hx, hw⟩ | ⟨j, hj, d, hd, rfl, rfl, hx, n, hn, hw⟩)
    · -- before the loop
      obtain ⟨m, hget, hnext⟩ := run_next hs hj hd
      have hdM := hM j (by omega) d hd
      have hdM' := hM (j + 1) (by omega) _ hnext
      refine ⟨m, hget, move d m w x (H - j) hx hdM (by omega) (fun _ => ⟨by omega, hdM'⟩) hw ?_⟩
      intro w' x' hx' hw'
      rcases Nat.lt_or_ge (j + 1) i with hlt | hge
      · exact Or.inl ⟨j + 1, hlt, _, hnext, rfl, rfl, hx', hw' _ (by omega) (by split_ifs <;> omega)⟩
      · obtain rfl : j + 1 = i := by omega
        have he : mv m d = s := Option.some.inj (hnext.symm.trans hs)
        rw [he] at hx' hw' ⊢
        exact enter w' x' hx' (hw' h (by omega) (by split_ifs <;> omega))
    · -- inside one period
      obtain ⟨m, hget, hnext⟩ := run_next hz hj hd
      have hdM := hMs j (by omega) d hd
      have hdM' := hMs (j + 1) (by omega) _ hnext
      have hcd := run_count hd
      have hlater : (mv m d).c ≤ z.c := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show j + 1 ≤ p by omega)
        rw [nrun_add, hnext, Option.bind_some] at hz
        exact (run_count hz).1
      have hcm : (mv m d).c = d.c + (if m.left then 1 else 0) := by unfold mv; split <;> simp
      rw [hcm] at hlater
      refine ⟨m, hget, move d m w x n hx hdM (by omega) (fun hl => ⟨?_, hdM'⟩) hw ?_⟩
      · rw [hl] at hlater
        simp only [if_true] at hlater
        omega
      intro w' x' hx' hw'
      rcases Nat.lt_or_ge (j + 1) p with hlt | hge
      · refine Or.inr ⟨j + 1, hlt, _, hnext, rfl, rfl, hx', if m.left then n - 1 else n + 1, ?_, ?_⟩
        · rw [hcm]
          split_ifs at hlater ⊢ <;> omega
        · exact hw' _ (by split_ifs <;> omega) le_rfl
      · obtain rfl : j + 1 = p := by omega
        have he : mv m d = z := Option.some.inj (hnext.symm.trans hz)
        have hzc := hcm
        rw [he] at hx' hw' hzc ⊢
        rw [← q, ← a]
        refine enter w' x' (r.trans hx') ?_
        rw [hw' h (by omega) (by split_ifs at hzc ⊢ <;> omega), l]

/-- The mirrored loop. -/
theorem loop_tabReg' {tb : Program 5} {i p h : ℕ} {s z : NC} (hp : 0 < p)
    (hs : nrun tb i nstart = some s) (hz : nrun tb p s = some z)
    (q : s.q = z.q) (a : s.a = z.a) (l : s.l = z.l) (r : s.r % 2^h = z.r % 2^h)
    (few : p ≤ h + (z.c - s.c)) (half : 2 * h ≤ p) : TabReg tb := by
  apply tabReg_flip
  obtain ⟨k1, f1, g1⟩ := flip_run i _ _ 0 hs
  obtain ⟨k2, f2, g2⟩ := flip_run p _ _ k1 hz
  have mono := count_mono p _ _ hz
  exact loop_tabReg hp f1 f2 q a l r (by simp only; omega) half

theorem loop_sound {tb : Program 5} {i p h : ℕ} {s z : NC} (hp : 0 < p)
    (hs : nrun tb i nstart = some s) (hz : nrun tb p s = some z)
    (q : s.q = z.q) (a : s.a = z.a) (r : s.r = z.r) (l : s.l % 2^h = z.l % 2^h)
    (few : z.c - s.c ≤ h) (half : 2 * h ≤ p) : TB tb := treeR_of_tab (loop_tabReg hp hs hz q a r l few half)

theorem loop_sound' {tb : Program 5} {i p h : ℕ} {s z : NC} (hp : 0 < p)
    (hs : nrun tb i nstart = some s) (hz : nrun tb p s = some z)
    (q : s.q = z.q) (a : s.a = z.a) (l : s.l = z.l) (r : s.r % 2^h = z.r % 2^h)
    (few : p ≤ h + (z.c - s.c)) (half : 2 * h ≤ p) : TB tb := treeR_of_tab (loop_tabReg' hp hs hz q a l r few half)

lemma reg_rename {P N : Machine (Fin 2) (Fin 5)} (e : Equiv.Perm (Fin 5)) (mirror : Bool) {s : Fin 5}
    (hN : ∀ q a, N (e q) a = (P q a).map fun (t, b) =>
      (t.map e, Stmt.write b.symbol (if mirror then (match b.dir with | .left => .right | .right => .left) else b.dir)))
    (h : ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S (e s) 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (N q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (N q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r))) :
    ∃ (L R : Type) (_ : Finite L) (_ : Finite R) (l₀ : L) (r₀ : R) (f : Fin 2 → L → L)
    (g : Fin 2 → R → R) (S : Fin 5 → Fin 2 → L → R → Prop), f 0 l₀ = l₀ ∧ g 0 r₀ = r₀ ∧ S s 0 l₀ r₀ ∧
    ∀ q a l r, S q a l r → ∃ t b,
      (P q a = some (some t, Stmt.write b Dir.right) ∧ ∀ a' r', g a' r' = r → S t a' (f b l) r') ∨
      (P q a = some (some t, Stmt.write b Dir.left) ∧ ∀ a' l', f a' l' = l → S t a' l' (g b r)) := by
  obtain ⟨L, R, iL, iR, l₀, r₀, f, g, S, hf, hg, h0, hS⟩ := h
  have back : ∀ q a t b (d : Dir), N (e q) a = some (some t, Stmt.write b d) →
      P q a = some (some (e.symm t), Stmt.write b
        (if mirror then (match d with | .left => .right | .right => .left) else d)) := by
    intro q a t b d h
    rw [hN] at h
    cases hp : P q a with
    | none => rw [hp] at h; cases h
    | some out =>
      obtain ⟨u, b', d'⟩ := out
      rw [hp] at h
      cases u with
      | none => simp at h
      | some u =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, Stmt.write.injEq] at h
        obtain ⟨h1, h2, h3⟩ := h
        subst h1 h2 h3
        cases mirror <;> cases d' <;> simp
  cases mirror with
  | false =>
    refine ⟨L, R, iL, iR, l₀, r₀, f, g, fun q a l r => S (e q) a l r, hf, hg, h0, ?_⟩
    intro q a l r hq
    obtain ⟨t, b, h | h⟩ := hS _ _ _ _ hq
    · exact ⟨e.symm t, b, Or.inl ⟨by simpa using back _ _ _ _ _ h.1, fun a' r' hr => by simpa using h.2 a' r' hr⟩⟩
    · exact ⟨e.symm t, b, Or.inr ⟨by simpa using back _ _ _ _ _ h.1, fun a' l' hl => by simpa using h.2 a' l' hl⟩⟩
  | true =>
    refine ⟨R, L, iR, iL, r₀, l₀, g, f, fun q a l r => S (e q) a r l, hg, hf, h0, ?_⟩
    intro q a l r hq
    obtain ⟨t, b, h | h⟩ := hS _ _ _ _ hq
    · exact ⟨e.symm t, b, Or.inr ⟨by simpa using back _ _ _ _ _ h.1, fun a' r' hr => by simpa using h.2 a' r' hr⟩⟩
    · exact ⟨e.symm t, b, Or.inl ⟨by simpa using back _ _ _ _ _ h.1, fun a' l' hl => by simpa using h.2 a' l' hl⟩⟩

theorem upperR_of_reindex {M : MachineOf 5} (e : Fin 5 ≃ Fin 5) (h0 : e 0 = 0) {limit : ℕ}
    (h : UpperR (reindex M e false) limit) : UpperR M limit := by
  rcases h with h | h | ⟨e', h0', c, hc, hf⟩
  · exact Or.inl ((reindex_haltsAfter M e h0 false limit).mp h)
  rotate_left
  · refine Or.inr (Or.inr ⟨e.trans e', by simp [h0, h0'], c, hc, ?_⟩)
    have h1 : reindex (reindex M e false) e' false = reindex M (e.trans e') false := by
      funext q a
      simp only [reindex, Equiv.symm_trans_apply, Option.map_map]
      congr 1
      funext x
      obtain ⟨u, y, d⟩ := x
      cases u <;> cases d <;> rfl
    rwa [h1] at hf
  · refine Or.inr (Or.inl <| reg_rename (P := M) (N := reindex M e false) e false (s := 0) ?_ (by rw [h0]; exact h))
    intro q a
    simp only [reindex, Equiv.symm_apply_apply]
    cases M q a with
    | none => rfl
    | some x => obtain ⟨u, b, d⟩ := x; cases d <;> rfl

/-! ### Exchanging two states that the table does not use -/

section Sym
variable (e : Fin 5 ≃ Fin 5)

def symKey (k : Key 5) : Key 5 := (e k.1, k.2)
def symMove (m : Move 5) : Move 5 := ⟨e m.state, m.write, m.left⟩

theorem sym_transport {M : MachineOf 5} {k : Key 5} {m : Move 5} (h : ongoing M k = some m) :
    ongoing (reindex M e false) (symKey e k) = some (symMove e m) := by
  have command := ongoing_command M k m h
  obtain ⟨q, a⟩ := k
  obtain ⟨s, w, d⟩ := m
  change M q a = (Move.mk s w d).command at command
  cases d <;> simp [ongoing, reindex, symKey, command, symMove, Move.command, orient]

/-- `tb` avoids `e`-moved states, so a bound for the exchanged new entry carries over. -/
theorem sym_sound {tb : Program 5} {h : Key 5} {m : Move 5} (h0 : e 0 = 0) (hh : e h.1 = h.1)
    (rows : ∀ q a m', tb.get (q, a) = some m' → e q = q ∧ e m'.state = m'.state)
    (good : TB ((h, symMove e m) :: tb)) : TB ((h, m) :: tb) := by
  intro M hm
  refine upperR_of_reindex e h0 (good _ ?_)
  intro k m' hk
  by_cases ek : k = h
  · subst ek
    have hk' : symMove e m = m' := by simpa [Program.get] using hk
    subst hk'
    have := sym_transport e (hm k m (by simp [Program.get]))
    rwa [show symKey e k = k from Prod.ext hh rfl] at this
  · have hk' : tb.get k = some m' := by simpa [Program.get, ek] using hk
    obtain ⟨r1, r2⟩ := rows k.1 k.2 m' hk'
    have := sym_transport e (hm k m' (by simp [Program.get, ek, hk']))
    rwa [show symKey e k = k from Prod.ext r1 rfl, show symMove e m' = m' by simp [symMove, r2]] at this

end Sym

end BB5.Sem

/-! Packed lanes: many small numbers side by side in one big number, and the operations that act on all lanes. -/

namespace BB5.Lane

/-- `f 0, f 1, ..., f (n-1)` packed with `S` bits each. -/
def pk (S : ℕ) : (ℕ → ℕ) → ℕ → ℕ
  | _, 0 => 0
  | f, n+1 => f 0 + 2^S * pk S (fun i => f (i+1)) n

variable {S : ℕ}

theorem pk_congr {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i, i < n → f i = g i) : pk S f n = pk S g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pk, pk, h 0 (by omega), ih fun i hi => h (i+1) (by omega)]

theorem pk_add (f g : ℕ → ℕ) (n : ℕ) : pk S f n + pk S g n = pk S (fun i => f i + g i) n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pk, pk, pk, ← ih]; ring

theorem pk_sub (f g : ℕ → ℕ) (n : ℕ) (h : ∀ i, i < n → g i ≤ f i) :
    pk S f n - pk S g n = pk S (fun i => f i - g i) n := by
  have e : pk S (fun i => f i - g i) n + pk S g n = pk S f n := by
    rw [pk_add]
    exact pk_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

theorem pk_mul (f : ℕ → ℕ) (n c : ℕ) : pk S f n * c = pk S (fun i => f i * c) n := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih => rw [pk, pk, ← ih]; ring

theorem testBit_pk {f : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (n j : ℕ) :
    (pk S f n).testBit j = (decide (j / S < n) && (f (j / S)).testBit (j % S)) := by
  induction n generalizing f j with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (hf 0)]
    by_cases h : j < S
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · have hj : S ≤ j := by omega
      rw [if_neg h, ih fun i => hf (i+1)]
      have e1 : j / S = (j - S) / S + 1 := by
        conv_lhs => rw [show j = (j - S) + S by omega]
        rw [Nat.add_div_right _ hS]
      have e2 : j % S = (j - S) % S := by
        conv_lhs => rw [show j = (j - S) + S by omega]
        rw [Nat.add_mod_right]
      rw [e1, e2]
      simp

theorem pk_land {f g : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) (n : ℕ) :
    pk S f n &&& pk S g n = pk S (fun i => f i &&& g i) n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, testBit_pk hS hf, testBit_pk hS hg,
    testBit_pk hS fun i => lt_of_le_of_lt Nat.and_le_left (hf i), Nat.testBit_and]
  cases decide (j / S < n) <;> simp

theorem pk_lor {f g : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) (n : ℕ) :
    pk S f n ||| pk S g n = pk S (fun i => f i ||| g i) n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, testBit_pk hS hf, testBit_pk hS hg,
    testBit_pk hS fun i => Nat.or_lt_two_pow (hf i) (hg i), Nat.testBit_or]
  cases decide (j / S < n) <;> simp

theorem pk_xor {f g : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) (n : ℕ) :
    pk S f n ^^^ pk S g n = pk S (fun i => f i ^^^ g i) n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, testBit_pk hS hf, testBit_pk hS hg,
    testBit_pk hS fun i => Nat.xor_lt_two_pow (hf i) (hg i), Nat.testBit_xor]
  cases decide (j / S < n) <;> simp

/-- A shift followed by a mask that keeps only bits coming from the own lane. -/
theorem pk_shr_land {f g : ℕ → ℕ} {c : ℕ} (hc : c < S) (hf : ∀ i, f i < 2^S)
    (hg : ∀ i, g i < 2^(S-c)) (n : ℕ) :
    (pk S f n >>> c) &&& pk S g n = pk S (fun i => (f i >>> c) &&& g i) n := by
  have hS : 0 < S := by omega
  have hg' : ∀ i, g i < 2^S := fun i => lt_of_lt_of_le (hg i) (Nat.pow_le_pow_right (by omega) (by omega))
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_pk hS hf, testBit_pk hS hg',
    testBit_pk hS fun i => lt_of_le_of_lt Nat.and_le_right (hg' i), Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases h : j % S + c < S
  · have e : c + j = (j % S + c) + S * (j / S) := by have := Nat.mod_add_div j S; omega
    have e1 : (c + j) / S = j / S := by
      rw [e, Nat.add_mul_div_left _ _ hS, Nat.div_eq_of_lt h, Nat.zero_add]
    have e2 : (c + j) % S = c + j % S := by
      rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_comm]
    rw [e1, e2]
    cases decide (j / S < n) <;> simp
  · have z : (g (j / S)).testBit (j % S) = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le (hg _) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [z]
    simp

/-- Halving is exact when every lane is even. -/
theorem pk_half {f : ℕ → ℕ} (h : ∀ i, f i % 2 = 0) (n : ℕ) :
    pk S f n >>> 1 = pk S (fun i => f i >>> 1) n := by
  have e : pk S f n = pk S (fun i => f i >>> 1) n * 2 := by
    rw [pk_mul]
    refine pk_congr fun i _ => ?_
    have := h i
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [e, Nat.shiftRight_eq_div_pow]
  omega

theorem pk_inj {f g : ℕ → ℕ} {n : ℕ} (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S)
    (h : pk S f n = pk S g n) : ∀ i, i < n → f i = g i := by
  induction n generalizing f g with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [pk, pk] at h
    have h0 := congrArg (· % 2^S) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at h0
    have h1 : pk S (fun i => f (i+1)) n = pk S (fun i => g (i+1)) n := by
      rw [h0] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos S) (Nat.add_left_cancel h)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih (fun i => hf (i+1)) (fun i => hg (i+1)) h1 i (by omega)

/-- Lane `i` of a packed number. -/
def lane (S X i : ℕ) : ℕ := (X >>> (S*i)) % 2^S

theorem lane_lt (S X i : ℕ) : lane S X i < 2^S := Nat.mod_lt _ (Nat.two_pow_pos S)

/-- Every number that is not too large is the pack of its lanes. -/
theorem pk_lane (X n : ℕ) (h : X < 2^(S*n)) : pk S (lane S X) n = X := by
  induction n generalizing X with
  | zero => simp at h; simp [pk, h]
  | succ n ih =>
    have e : (fun i => lane S X (i+1)) = lane S (X >>> S) := by
      funext i
      rw [lane, lane, ← Nat.shiftRight_add, show S * (i+1) = S + S*i by ring]
    rw [pk, e, ih]
    · simp only [lane, Nat.mul_zero, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one]
      exact Nat.mod_add_div X (2^S)
    · rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← Nat.pow_add]
      rwa [show S * n + S = S * (n+1) by ring]

theorem pk_split (f : ℕ → ℕ) (a b : ℕ) :
    pk S f (a+b) = pk S f a + 2^(S*a) * pk S (fun i => f (a+i)) b := by
  induction a generalizing f with
  | zero => simp [pk]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by ring, pk, pk, ih, show S*(a+1) = S + S*a by ring, Nat.pow_add]
    have e : (fun i => f (a + i + 1)) = fun i => f (a + 1 + i) := by funext i; congr 1; ring
    rw [e]
    ring

/-- Every wide lane is spread over `m` narrow lanes. -/
theorem pk_spread (f g : ℕ → ℕ) (n m : ℕ) (hm : 0 < m) :
    pk (S*m) f n * pk S g m = pk S (fun x => f (x/m) * g (x%m)) (m*n) := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih =>
    rw [pk, Nat.add_mul, Nat.mul_assoc, ih, show m*(n+1) = m + m*n by ring, pk_split]
    congr 1
    · rw [Nat.mul_comm, pk_mul]
      refine pk_congr fun i hi => ?_
      rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.mul_comm]
    · congr 1
      refine pk_congr fun i _ => ?_
      rw [Nat.add_div_left _ hm, Nat.add_mod_left]

/-- The number with bit 0 of every lane set. -/
def ones (S n : ℕ) : ℕ := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul S n)) 1) (Nat.sub (Nat.shiftLeft 1 S) 1)

theorem ones_eq (hS : 0 < S) (n : ℕ) : ones S n = pk S (fun _ => 1) n := by
  have key : pk S (fun _ => 1) n * (2^S - 1) = 2^(S*n) - 1 := by
    induction n with
    | zero => simp [pk]
    | succ n ih =>
      have p1 : 0 < 2^S := Nat.two_pow_pos S
      have p2 : 0 < 2^(S*n) := Nat.two_pow_pos _
      rw [pk, Nat.add_mul, Nat.mul_assoc, ih, Nat.mul_add, Nat.pow_add, Nat.mul_one, Nat.mul_comm (2^(S*n)) (2^S)]
      obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp p1)
      obtain ⟨y, hy⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp p2)
      rw [hx, hy, Nat.succ_sub_one, Nat.succ_sub_one, show x.succ * y.succ = (1 * x + x.succ * y) + 1 by
        rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one]; ring, Nat.add_sub_cancel]
  have pos : 0 < 2^S - 1 := by
    have : 2^1 ≤ 2^S := Nat.pow_le_pow_right (by omega) hS
    omega
  change ((1 <<< (S*n)) - 1) / ((1 <<< S) - 1) = _
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, ← key, Nat.mul_div_cancel _ pos]

end BB5.Lane


/-! Simulation of many tables at once: every table owns one lane of a few big numbers. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- `K` one-hot state, `A` scanned symbol, `L`, `R` tape halves, `C` number of left moves, `M` collected marks. -/
structure St where
  K : ℕ
  A : ℕ
  L : ℕ
  R : ℕ
  C : ℕ
  M : ℕ

def look (T0 Tx low K A : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.mul K 0x41041041041) (Nat.xor T0 (Nat.land Tx (Nat.mul A 0xffffffffffff)))) low

def nextK (mq m31 X : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Nat.mul (Nat.land (Nat.shiftRight X 17) mq) 0x108421) 20) m31

def bitAt (o X c : ℕ) : ℕ := Nat.land (Nat.shiftRight X c) o

/-- Pop from the lanes of `P`, push `w` on the lanes of `Q`. -/
def tape (o P Q w : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight (Nat.sub P (Nat.land P o)) 1) (Nat.add (Nat.add Q Q) w)

def step (full T0 Tx o low mq m31 : ℕ) (s : St) : St :=
  let X := look T0 Tx low s.K s.A
  let D := bitAt o X 11
  let w := bitAt o X 5
  let Dm := Nat.mul D full
  let wl := Nat.land w D
  let Ll := Nat.land s.L Dm
  let Rl := Nat.land s.R Dm
  let Rr := Nat.sub s.R Rl
  ⟨nextK mq m31 X, Nat.add (Nat.land Ll o) (Nat.land Rr o),
    tape o Ll (Nat.sub s.L Ll) (Nat.sub w wl), tape o Rr Rl wl, Nat.add s.C D, Nat.lor s.M X⟩

/-- The same step for a single lane. -/
abbrev lstep (S t0 tx : ℕ) : St → St := step (2^S-1) t0 tx 1 0x7df7df7df7df 0x1041041 31

def pkS (S n : ℕ) (f : ℕ → St) : St :=
  ⟨pk S (fun i => (f i).K) n, pk S (fun i => (f i).A) n, pk S (fun i => (f i).L) n,
    pk S (fun i => (f i).R) n, pk S (fun i => (f i).C) n, pk S (fun i => (f i).M) n⟩

structure Bd (t : ℕ) (s : St) : Prop where
  K : s.K < 32
  A : s.A < 2
  L : s.L < 2^t
  R : s.R < 2^t
  C : s.C ≤ t
  M : s.M < 2^48

theorem look_lt {t0 tx k a : ℕ} (hk : k < 32) : look t0 tx 0x7df7df7df7df k a < 2^48 := by
  have h : (k * 0x41041041041) &&& (t0 ^^^ (tx &&& (a * 0xffffffffffff))) ≤ k * 0x41041041041 := Nat.and_le_left
  change ((k * 0x41041041041) &&& (t0 ^^^ (tx &&& (a * 0xffffffffffff)))) + 0x7df7df7df7df < 2^48
  omega

theorem bitAt_le (X c : ℕ) : bitAt 1 X c ≤ 1 := Nat.and_le_right

theorem nextK_lt (X : ℕ) : nextK 0x1041041 31 X < 32 :=
  lt_of_le_of_lt (Nat.and_le_right : _ ≤ 31) (by decide)

section Pack
variable {S n : ℕ} (hS : 63 ≤ S)
include hS

theorem p48 : 2^48 < 2^S := Nat.pow_lt_pow_right (by decide) (by omega)

theorem look_pk {t0 tx K A : ℕ → ℕ} (h0 : ∀ i, t0 i < 2^48) (hx : ∀ i, tx i < 2^48)
    (hK : ∀ i, K i < 32) (hA : ∀ i, A i < 2) :
    look (pk S t0 n) (pk S tx n) (pk S (fun _ => 0x7df7df7df7df) n) (pk S K n) (pk S A n) =
      pk S (fun i => look (t0 i) (tx i) 0x7df7df7df7df (K i) (A i)) n := by
  have p := p48 hS
  have pos : 0 < S := by omega
  have b1 : ∀ i, A i * 0xffffffffffff < 2^S := fun i => by have := hA i; omega
  have b2 : ∀ i, tx i &&& (A i * 0xffffffffffff) < 2^48 := fun i => lt_of_le_of_lt Nat.and_le_left (hx i)
  have b3 : ∀ i, t0 i ^^^ (tx i &&& (A i * 0xffffffffffff)) < 2^48 := fun i => Nat.xor_lt_two_pow (h0 i) (b2 i)
  have b4 : ∀ i, K i * 0x41041041041 < 2^S := fun i => by have := hK i; omega
  change ((pk S K n * 0x41041041041) &&& (pk S t0 n ^^^ (pk S tx n &&& (pk S A n * 0xffffffffffff)))) +
    pk S (fun _ => 0x7df7df7df7df) n = _
  rw [pk_mul, pk_mul, pk_land pos (fun i => (hx i).trans p) b1,
    pk_xor pos (fun i => (h0 i).trans p) (fun i => (b2 i).trans p), pk_land pos b4 (fun i => (b3 i).trans p), pk_add]
  rfl

theorem bitAt_pk {X : ℕ → ℕ} (hX : ∀ i, X i < 2^48) {c : ℕ} (hc : c < S) :
    bitAt (pk S (fun _ => 1) n) (pk S X n) c = pk S (fun i => bitAt 1 (X i) c) n :=
  pk_shr_land hc (fun i => (hX i).trans (p48 hS))
    (fun _ => Nat.one_lt_two_pow (by omega)) n

theorem nextK_pk {X : ℕ → ℕ} (hX : ∀ i, X i < 2^48) :
    nextK (pk S (fun _ => 0x1041041) n) (pk S (fun _ => 31) n) (pk S X n) =
      pk S (fun i => nextK 0x1041041 31 (X i)) n := by
  have p := p48 hS
  have q17 : 2^25 ≤ 2^(S-17) := Nat.pow_le_pow_right (by decide) (by omega)
  have q20 : 2^25 ≤ 2^(S-20) := Nat.pow_le_pow_right (by decide) (by omega)
  change ((((pk S X n >>> 17) &&& pk S (fun _ => 0x1041041) n) * 0x108421) >>> 20) &&& pk S (fun _ => 31) n = _
  rw [pk_shr_land (by omega) (fun i => (hX i).trans p) (fun _ => by omega), pk_mul,
    pk_shr_land (by omega) (fun i => ?_) (fun _ => by omega)]
  · rfl
  · have : (X i >>> 17) &&& 0x1041041 ≤ 0x1041041 := Nat.and_le_right
    omega

theorem tape_pk {P Q w : ℕ → ℕ} (hP : ∀ i, P i < 2^S) :
    tape (pk S (fun _ => 1) n) (pk S P n) (pk S Q n) (pk S w n) =
      pk S (fun i => tape 1 (P i) (Q i) (w i)) n := by
  have pos : 0 < S := by omega
  have b : ∀ _ : ℕ, 1 < 2^S := fun _ => Nat.one_lt_two_pow (by omega)
  change ((pk S P n - (pk S P n &&& pk S (fun _ => 1) n)) >>> 1) + ((pk S Q n + pk S Q n) + pk S w n) = _
  rw [pk_land pos hP b, pk_sub _ _ _ (fun i _ => Nat.and_le_left), pk_half (fun i => ?_), pk_add, pk_add, pk_add]
  · rfl
  · have := Nat.and_one_is_mod (P i)
    omega

theorem step_pk {t : ℕ} (ht : t < S) {t0 tx : ℕ → ℕ} (h0 : ∀ i, t0 i < 2^48) (hx : ∀ i, tx i < 2^48)
    {f : ℕ → St} (hf : ∀ i, Bd t (f i)) :
    step (2^S-1) (pk S t0 n) (pk S tx n) (pk S (fun _ => 1) n) (pk S (fun _ => 0x7df7df7df7df) n)
      (pk S (fun _ => 0x1041041) n) (pk S (fun _ => 31) n) (pkS S n f) =
      pkS S n fun i => lstep S (t0 i) (tx i) (f i) := by
  have p := p48 hS
  have pos : 0 < S := by omega
  have pt : 2^t ≤ 2^S := Nat.pow_le_pow_right (by decide) ht.le
  have one : 1 < 2^S := Nat.one_lt_two_pow (by omega)
  let X : ℕ → ℕ := fun i => look (t0 i) (tx i) 0x7df7df7df7df (f i).K (f i).A
  let D : ℕ → ℕ := fun i => bitAt 1 (X i) 11
  let w : ℕ → ℕ := fun i => bitAt 1 (X i) 5
  let Dm : ℕ → ℕ := fun i => Nat.mul (D i) (2^S-1)
  let wl : ℕ → ℕ := fun i => Nat.land (w i) (D i)
  let Ll : ℕ → ℕ := fun i => Nat.land (f i).L (Dm i)
  let Rl : ℕ → ℕ := fun i => Nat.land (f i).R (Dm i)
  let Rr : ℕ → ℕ := fun i => Nat.sub (f i).R (Rl i)
  have bX : ∀ i, X i < 2^48 := fun i => look_lt (hf i).K
  have bD : ∀ i, D i ≤ 1 := fun i => bitAt_le _ _
  have bw : ∀ i, w i ≤ 1 := fun i => bitAt_le _ _
  have bDm : ∀ i, Dm i < 2^S := fun i => by
    have := Nat.mul_le_mul_right (2^S-1) (bD i)
    change D i * (2^S-1) < 2^S
    omega
  have bL : ∀ i, (f i).L < 2^S := fun i => lt_of_lt_of_le (hf i).L pt
  have bR : ∀ i, (f i).R < 2^S := fun i => lt_of_lt_of_le (hf i).R pt
  have bLl : ∀ i, Ll i ≤ (f i).L := fun i => Nat.and_le_left
  have bRl : ∀ i, Rl i ≤ (f i).R := fun i => Nat.and_le_left
  have bRr : ∀ i, Rr i ≤ (f i).R := fun i => Nat.sub_le _ _
  have eX : look (pk S t0 n) (pk S tx n) (pk S (fun _ => 0x7df7df7df7df) n) (pk S (fun i => (f i).K) n)
      (pk S (fun i => (f i).A) n) = pk S X n := look_pk hS h0 hx (fun i => (hf i).K) (fun i => (hf i).A)
  have eD : bitAt (pk S (fun _ => 1) n) (pk S X n) 11 = pk S D n := bitAt_pk hS bX (by omega)
  have ew : bitAt (pk S (fun _ => 1) n) (pk S X n) 5 = pk S w n := bitAt_pk hS bX (by omega)
  have eDm : Nat.mul (pk S D n) (2^S-1) = pk S Dm n := pk_mul _ _ _
  have ewl : Nat.land (pk S w n) (pk S D n) = pk S wl n :=
    pk_land pos (fun i => lt_of_le_of_lt (bw i) one) (fun i => lt_of_le_of_lt (bD i) one) n
  have eLl : Nat.land (pk S (fun i => (f i).L) n) (pk S Dm n) = pk S Ll n := pk_land pos bL bDm n
  have eRl : Nat.land (pk S (fun i => (f i).R) n) (pk S Dm n) = pk S Rl n := pk_land pos bR bDm n
  have eRr : Nat.sub (pk S (fun i => (f i).R) n) (pk S Rl n) = pk S Rr n := pk_sub _ _ _ fun i _ => bRl i
  have eLr : Nat.sub (pk S (fun i => (f i).L) n) (pk S Ll n) = pk S (fun i => Nat.sub (f i).L (Ll i)) n :=
    pk_sub _ _ _ fun i _ => bLl i
  have eww : Nat.sub (pk S w n) (pk S wl n) = pk S (fun i => Nat.sub (w i) (wl i)) n :=
    pk_sub _ _ _ fun i _ => Nat.and_le_left
  have aL : Nat.land (pk S Ll n) (pk S (fun _ => 1) n) = pk S (fun i => Nat.land (Ll i) 1) n :=
    pk_land pos (fun i => lt_of_le_of_lt (bLl i) (bL i)) (fun _ => one) n
  have aR : Nat.land (pk S Rr n) (pk S (fun _ => 1) n) = pk S (fun i => Nat.land (Rr i) 1) n :=
    pk_land pos (fun i => lt_of_le_of_lt (bRr i) (bR i)) (fun _ => one) n
  have eA : Nat.add (pk S (fun i => Nat.land (Ll i) 1) n) (pk S (fun i => Nat.land (Rr i) 1) n) =
      pk S (fun i => Nat.add (Nat.land (Ll i) 1) (Nat.land (Rr i) 1)) n := pk_add _ _ _
  have eC : Nat.add (pk S (fun i => (f i).C) n) (pk S D n) = pk S (fun i => Nat.add (f i).C (D i)) n := pk_add _ _ _
  have eM : Nat.lor (pk S (fun i => (f i).M) n) (pk S X n) = pk S (fun i => Nat.lor (f i).M (X i)) n :=
    pk_lor pos (fun i => (hf i).M.trans p) (fun i => (bX i).trans p) n
  simp only [step, pkS]
  rw [eX, eD, ew, eDm, ewl, eLl, eRl, eRr, eLr, eww, aL, aR, eA, eC, eM, nextK_pk hS bX,
    tape_pk hS (fun i => lt_of_le_of_lt (bLl i) (bL i)), tape_pk hS (fun i => lt_of_le_of_lt (bRr i) (bR i))]

omit hS in
theorem tape_lt {t P Q w : ℕ} (h : P + Q < 2^t) (hw : w ≤ 1) : tape 1 P Q w < 2^(t+1) := by
  change ((P - (P &&& 1)) >>> 1) + ((Q + Q) + w) < 2^(t+1)
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ]
  omega

omit hS in
theorem lstep_bd {t : ℕ} (ht : t < S) {t0 tx : ℕ} {s : St} (hs : Bd t s) : Bd (t+1) (lstep S t0 tx s) := by
  have bX : look t0 tx 0x7df7df7df7df s.K s.A < 2^48 := look_lt hs.K
  have bw := bitAt_le (look t0 tx 0x7df7df7df7df s.K s.A) 5
  have bD := bitAt_le (look t0 tx 0x7df7df7df7df s.K s.A) 11
  refine ⟨nextK_lt _, ?_, ?_, ?_, ?_, Nat.or_lt_two_pow hs.M bX⟩
  · simp only [lstep, step]
    generalize bitAt 1 (look t0 tx 0x7df7df7df7df s.K s.A) 11 = D at bD
    rcases (by omega : D = 0 ∨ D = 1) with rfl | rfl
    · have e : ∀ x : ℕ, Nat.land x (Nat.mul 0 (2^S-1)) = 0 := fun x => by
        rw [show Nat.mul 0 (2^S-1) = 0 from Nat.zero_mul _]; exact Nat.and_zero x
      rw [e, e]
      have h1 : Nat.land 0 1 = 0 := by decide
      have h2 : Nat.land (Nat.sub s.R 0) 1 ≤ 1 := Nat.and_le_right
      rw [h1]
      change 0 + _ < 2
      omega
    · have h1 : Nat.land (Nat.land s.L (Nat.mul 1 (2^S-1))) 1 ≤ 1 := Nat.and_le_right
      have h2 : Nat.land (Nat.sub s.R (Nat.land s.R (Nat.mul 1 (2^S-1)))) 1 ≤ 1 := Nat.and_le_right
      have hR : s.R < 2^S := lt_of_lt_of_le hs.R (Nat.pow_le_pow_right (by decide) ht.le)
      have e : Nat.land s.R (Nat.mul 1 (2^S-1)) = s.R := by
        rw [show Nat.mul 1 (2^S-1) = 2^S-1 from Nat.one_mul _]
        exact (Nat.and_two_pow_sub_one_eq_mod s.R S).trans (Nat.mod_eq_of_lt hR)
      rw [e, show Nat.sub s.R s.R = 0 from Nat.sub_self _, show Nat.land 0 1 = 0 by decide]
      change _ + 0 < 2
      omega
  · refine tape_lt ?_ (le_trans (Nat.sub_le _ _) bw)
    have := hs.L
    have h2 : Nat.land s.L (Nat.mul (bitAt 1 (look t0 tx 0x7df7df7df7df s.K s.A) 11) (2^S-1)) ≤ s.L := Nat.and_le_left
    have e := Nat.add_sub_cancel' h2
    exact lt_of_eq_of_lt e this
  · refine tape_lt ?_ (le_trans (Nat.and_le_left) bw)
    have := hs.R
    have h2 : Nat.land s.R (Nat.mul (bitAt 1 (look t0 tx 0x7df7df7df7df s.K s.A) 11) (2^S-1)) ≤ s.R := Nat.and_le_left
    have e := Nat.sub_add_cancel h2
    exact lt_of_eq_of_lt e this
  · exact Nat.add_le_add hs.C bD

end Pack

end BB5.Engine


/-! What one lane computes: the numeric run of its table. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Bit `c` of an entry: 0 written symbol, 1 left move, 2-6 next state, 7 mark. -/
def eb (mk : Bool) (e : Option (Move 5)) (c : ℕ) : ℕ :=
  if c = 7 then (if mk then 1 else 0) else
  match e with
  | none => 0
  | some m => if c = 0 then m.write.val else if c = 1 then (if m.left then 1 else 0)
      else if c = 2 + m.state.val then 1 else 0

theorem eb_le (mk : Bool) (e : Option (Move 5)) (c : ℕ) : eb mk e c ≤ 1 := by
  unfold eb
  have hw : ∀ m : Move 5, m.write.val ≤ 1 := fun m => by have := m.write.isLt; omega
  cases e with
  | none => simp only; split <;> [split; skip] <;> omega
  | some m => have := hw m; simp only; split_ifs <;> omega

def rowv (tb : Program 5) (h : Option (Key 5)) (a : Symbol) (c : ℕ) : ℕ :=
  eb (decide (h = some (0, a))) (tb.get (0, a)) c + eb (decide (h = some (1, a))) (tb.get (1, a)) c * 2 +
  eb (decide (h = some (2, a))) (tb.get (2, a)) c * 4 + eb (decide (h = some (3, a))) (tb.get (3, a)) c * 8 +
  eb (decide (h = some (4, a))) (tb.get (4, a)) c * 16

theorem rowv_lt (tb : Program 5) (h : Option (Key 5)) (a : Symbol) (c : ℕ) : rowv tb h a c < 32 := by
  unfold rowv
  have h0 := eb_le (decide (h = some (0, a))) (tb.get (0, a)) c
  have h1 := eb_le (decide (h = some (1, a))) (tb.get (1, a)) c
  have h2 := eb_le (decide (h = some (2, a))) (tb.get (2, a)) c
  have h3 := eb_le (decide (h = some (3, a))) (tb.get (3, a)) c
  have h4 := eb_le (decide (h = some (4, a))) (tb.get (4, a)) c
  omega

theorem sel5 : ∀ e0 e1 e2 e3 e4 : Fin 2, ∀ q : Fin 5,
    (2^q.val) &&& (e0.val + e1.val*2 + e2.val*4 + e3.val*8 + e4.val*16) =
      (match q with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 : Fin 2).val * 2^q.val := by decide +kernel

theorem rowv_sel (tb : Program 5) (h : Option (Key 5)) (a : Symbol) (c : ℕ) (q : Fin 5) :
    (2^q.val) &&& rowv tb h a c = eb (decide (h = some (q, a))) (tb.get (q, a)) c * 2^q.val := by
  have f : ∀ mk e, eb mk e c < 2 := fun mk e => Nat.lt_succ_of_le (eb_le mk e c)
  have := sel5 ⟨_, f (decide (h = some (0, a))) (tb.get (0, a))⟩ ⟨_, f (decide (h = some (1, a))) (tb.get (1, a))⟩
    ⟨_, f (decide (h = some (2, a))) (tb.get (2, a))⟩ ⟨_, f (decide (h = some (3, a))) (tb.get (3, a))⟩
    ⟨_, f (decide (h = some (4, a))) (tb.get (4, a))⟩ q
  unfold rowv
  rw [this]
  fin_cases q <;> rfl

/-- The half table for scanned symbol `a`, with a mark on the key `h`. -/
def hwm (tb : Program 5) (h : Option (Key 5)) (a : Symbol) : ℕ := pk 6 (rowv tb h a) 8

theorem pk_lt {S : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i < 2^S) (n : ℕ) : pk S f n < 2^(S*n) := by
  induction n generalizing f with
  | zero => simp [pk]
  | succ n ih =>
    have h1 := ih fun i => hf (i+1)
    have h0 := hf 0
    rw [pk, show S*(n+1) = S + S*n by ring, Nat.pow_add]
    have : 2^S * (pk S (fun i => f (i+1)) n + 1) ≤ 2^S * 2^(S*n) := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add] at this
    omega

theorem hwm_lt (tb : Program 5) (h : Option (Key 5)) (a : Symbol) : hwm tb h a < 2^48 :=
  pk_lt (S := 6) (fun c => (rowv_lt tb h a c).trans (by decide)) 8

theorem rep_pow : ∀ q : Fin 5, 2^q.val * 0x41041041041 = pk 6 (fun _ => 2^q.val) 8 := by decide +kernel

/-- The word that a lane reads off for an entry. -/
def ew (mk : Bool) (e : Option (Move 5)) (q : ℕ) : ℕ := pk 6 (fun c => eb mk e c * 2^q) 8 + 0x7df7df7df7df

theorem look_entry (tb : Program 5) (h : Option (Key 5)) (q : Fin 5) (a : Symbol) :
    look (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1) 0x7df7df7df7df (2^q.val) a.val =
      ew (decide (h = some (q, a))) (tb.get (q, a)) q.val := by
  have h0 := hwm_lt tb h 0
  have h1 := hwm_lt tb h 1
  have sel : hwm tb h 0 ^^^ ((hwm tb h 0 ^^^ hwm tb h 1) &&& (a.val * 0xffffffffffff)) = hwm tb h a := by
    rcases (by omega : a.val = 0 ∨ a.val = 1) with e | e
    · have : a = 0 := Fin.ext e
      subst this
      simp
    · have : a = 1 := Fin.ext e
      subst this
      rw [show ((1 : Symbol).val * 0xffffffffffff) = 2^48 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (Nat.xor_lt_two_pow h0 h1), ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  change ((2^q.val * 0x41041041041) &&& (hwm tb h 0 ^^^ ((hwm tb h 0 ^^^ hwm tb h 1) &&& (a.val * 0xffffffffffff)))) + _ = _
  have b1 : ∀ _ : ℕ, 2^q.val < 2^6 := fun _ => Nat.pow_lt_pow_right (by decide) (by omega)
  rw [sel, rep_pow, hwm, pk_land (by decide) b1 (fun c => (rowv_lt tb h a c).trans (by decide)), ew]
  congr 1
  exact pk_congr fun c _ => rowv_sel tb h a c q

theorem look_dead (t0 tx a : ℕ) : look t0 tx 0x7df7df7df7df 0 a = 0x7df7df7df7df := by
  change ((0 * 0x41041041041) &&& _) + _ = _
  rw [Nat.zero_mul, Nat.zero_and, Nat.zero_add]

theorem fields : ∀ (mk : Bool) (s : Fin 5) (w : Symbol) (d : Bool) (q : Fin 5),
    bitAt 1 (ew mk (some ⟨s, w, d⟩) q.val) 11 = (if d then 1 else 0) ∧
    bitAt 1 (ew mk (some ⟨s, w, d⟩) q.val) 5 = w.val ∧
    nextK 0x1041041 31 (ew mk (some ⟨s, w, d⟩) q.val) = 2^s.val ∧
    (ew mk (some ⟨s, w, d⟩) q.val).testBit 47 = mk := by decide +kernel

theorem fields_none : ∀ (mk : Bool) (q : Fin 5),
    nextK 0x1041041 31 (ew mk none q.val) = 0 ∧ (ew mk none q.val).testBit 47 = mk := by decide +kernel

theorem fields_dead : nextK 0x1041041 31 0x7df7df7df7df = 0 ∧ Nat.testBit 0x7df7df7df7df 47 = false := by decide +kernel

/-- The lane state describes a configuration of the run, or the run is stuck. -/
def Rel (s : St) : Option NC → Prop
  | none => s.K = 0
  | some c => s.K = 2^c.q.val ∧ s.A = c.a.val ∧ s.L = c.l ∧ s.R = c.r ∧ s.C = c.c

theorem land_full {S x : ℕ} (h : x < 2^S) : Nat.land x (Nat.mul 1 (2^S-1)) = x := by
  rw [show Nat.mul 1 (2^S-1) = 2^S-1 from Nat.one_mul _]
  exact (Nat.and_two_pow_sub_one_eq_mod x S).trans (Nat.mod_eq_of_lt h)

theorem land_none (S x : ℕ) : Nat.land x (Nat.mul 0 (2^S-1)) = 0 := by
  rw [show Nat.mul 0 (2^S-1) = 0 from Nat.zero_mul _]
  exact Nat.and_zero x

theorem tape_pop (x : ℕ) : tape 1 x 0 0 = x / 2 := by
  change ((x - (x &&& 1)) >>> 1) + ((0 + 0) + 0) = x / 2
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  omega

theorem tape_push (x w : ℕ) : tape 1 0 x w = 2 * x + w := by
  change ((0 - (0 &&& 1)) >>> 1) + ((x + x) + w) = 2 * x + w
  simp
  omega

theorem rel_step {S t : ℕ} (ht : t < S) (tb : Program 5) (h : Option (Key 5)) {s : St} {c : Option NC}
    (bd : Bd t s) (rel : Rel s c) :
    Rel (lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1) s) (c.bind (nst tb)) := by
  cases c with
  | none =>
    have hK : s.K = 0 := rel
    change nextK _ _ (look _ _ _ s.K s.A) = 0
    rw [hK, look_dead]
    exact fields_dead.1
  | some c =>
    obtain ⟨hK, hA, hL, hR, hC⟩ := rel
    have pt : 2^t ≤ 2^S := Nat.pow_le_pow_right (by decide) ht.le
    have bL : c.l < 2^S := hL ▸ lt_of_lt_of_le bd.L pt
    have bR : c.r < 2^S := hR ▸ lt_of_lt_of_le bd.R pt
    rw [Option.bind_some, nst]
    have eX := look_entry tb h c.q c.a
    cases e : tb.get (c.q, c.a) with
    | none =>
      rw [e] at eX
      change nextK _ _ (look _ _ _ s.K s.A) = 0
      rw [hK, hA, eX]
      exact (fields_none _ _).1
    | some m =>
      obtain ⟨st, w, d⟩ := m
      rw [e] at eX
      obtain ⟨f1, f2, f3, _⟩ := fields (decide (h = some (c.q, c.a))) st w d c.q
      have hw := w.isLt
      simp only [lstep, step, Option.map_some]
      rw [hK, hA, eX, f1, f2, f3, hL, hR, hC]
      cases d with
      | false =>
        have e0 : Nat.land w.val 0 = 0 := Nat.and_zero _
        have e1 : Nat.land 0 1 = 0 := by decide
        have e2 : ∀ x : ℕ, Nat.sub x 0 = x := fun _ => rfl
        simp only [Bool.false_eq_true, if_false, land_none, e0, e1, e2, tape_push, tape_pop]
        refine ⟨rfl, ?_, rfl, rfl, rfl⟩
        change 0 + (c.r &&& 1) = c.r % 2
        rw [Nat.and_one_is_mod, Nat.zero_add]
      | true =>
        have e0 : Nat.land w.val 1 = w.val := (Nat.and_one_is_mod _).trans (Nat.mod_eq_of_lt hw)
        have e1 : Nat.land 0 1 = 0 := by decide
        have e2 : ∀ x : ℕ, Nat.sub x x = 0 := fun x => Nat.sub_self x
        simp only [if_true, land_full bL, land_full bR, e0, e1, e2, tape_push, tape_pop]
        refine ⟨rfl, ?_, rfl, rfl, rfl⟩
        change (c.l &&& 1) + 0 = c.l % 2
        rw [Nat.and_one_is_mod, Nat.add_zero]

theorem mark_step {S : ℕ} (tb : Program 5) (h : Option (Key 5)) {s : St} {c : Option NC} (rel : Rel s c)
    (m : (lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1) s).M.testBit 47 = true) :
    s.M.testBit 47 = true ∨ ∃ d, c = some d ∧ h = some (d.q, d.a) := by
  change (s.M ||| look _ _ _ s.K s.A).testBit 47 = true at m
  rw [Nat.testBit_or, Bool.or_eq_true] at m
  refine m.imp id fun m => ?_
  cases c with
  | none =>
    have hK : s.K = 0 := rel
    rw [hK, look_dead, fields_dead.2] at m
    cases m
  | some d =>
    obtain ⟨hK, hA, _⟩ := rel
    rw [hK, hA, look_entry] at m
    refine ⟨d, rfl, ?_⟩
    cases e : tb.get (d.q, d.a) with
    | none => rw [e, (fields_none _ _).2] at m; exact of_decide_eq_true m
    | some v =>
      obtain ⟨st, w, dd⟩ := v
      rw [e, (fields _ _ _ _ _).2.2.2] at m
      exact of_decide_eq_true m

def init1 : St := ⟨1, 0, 0, 0, 0, 0⟩

theorem init1_bd : Bd 0 init1 := ⟨by decide, by decide, by decide, by decide, le_rfl, by decide⟩

theorem run_bd {S t0 tx : ℕ} (t : ℕ) (ht : t ≤ S) : Bd t ((lstep S t0 tx)^[t] init1) := by
  induction t with
  | zero => exact init1_bd
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact lstep_bd (by omega) (ih (by omega))

theorem run_rel {S : ℕ} (tb : Program 5) (h : Option (Key 5)) (t : ℕ) (ht : t ≤ S) :
    Rel ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[t] init1) (nrun tb t nstart) := by
  induction t with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', nrun_succ]
    exact rel_step (by omega) tb h (run_bd t (by omega)) (ih (by omega))

theorem run_mark {S : ℕ} (tb : Program 5) (h : Option (Key 5)) (t : ℕ) (ht : t ≤ S)
    (m : ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[t] init1).M.testBit 47 = true) :
    ∃ j d, j < t ∧ nrun tb j nstart = some d ∧ h = some (d.q, d.a) := by
  induction t with
  | zero => simp [init1] at m
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at m
    rcases mark_step tb h (run_rel tb h t (by omega)) m with m | ⟨d, e, k⟩
    · obtain ⟨j, d, hj, r⟩ := ih (by omega) m
      exact ⟨j, d, by omega, r⟩
    · exact ⟨t, d, by omega, e, k⟩

/-! ### History -/

def hist (F : St → St) : ℕ → St → List St → List St
  | 0, s, h => s :: h
  | n+1, s, h => bif Nat.beq (Nat.add (F s).L (F s).R) 0 then hist F n (F s) (s :: h) else hist F n (F s) (s :: h)

def get : List St → ℕ → St
  | [], _ => ⟨0, 0, 0, 0, 0, 0⟩
  | s :: _, 0 => s
  | _ :: h, n+1 => get h n

theorem hist_succ (F : St → St) (n : ℕ) (s : St) (h : List St) : hist F (n+1) s h = hist F n (F s) (s :: h) := by
  rw [hist]
  cases Nat.beq (Nat.add (F s).L (F s).R) 0 <;> rfl

theorem get_old (F : St → St) (n j : ℕ) (s : St) (h : List St) : get (hist F n s h) (n+1+j) = get h j := by
  induction n generalizing s h j with
  | zero => rw [show 0+1+j = j+1 by omega]; rfl
  | succ n ih => rw [hist_succ, show n+1+1+j = n+1+(j+1) by omega, ih]; rfl

theorem get_hist (F : St → St) (n D : ℕ) (hD : D ≤ n) (s : St) (h : List St) :
    get (hist F n s h) D = F^[n-D] s := by
  induction n generalizing s h with
  | zero => have : D = 0 := by omega
            subst this; rfl
  | succ n ih =>
    rw [hist_succ]
    rcases Nat.lt_or_ge n D with hn | hn
    · have : D = n+1+0 := by omega
      rw [this, get_old]
      simp [get]
    · rw [ih hn, show n+1-D = (n-D)+1 by omega, Function.iterate_succ_apply]

/-! ### Loop detection -/

/-- One in every lane whose number is not zero. -/
def nz (S1 full1 o n : ℕ) : ℕ := Nat.land (Nat.shiftRight (Nat.add n (Nat.mul o full1)) S1) o

def loopN1 (o D : ℕ) (z s : St) : ℕ :=
  let h := Nat.div D 2
  Nat.lor (Nat.lor (Nat.lor (Nat.xor z.K s.K) (Nat.xor z.A s.A)) (Nat.xor z.R s.R))
    (Nat.lor (Nat.land (Nat.xor z.L s.L) (Nat.mul o (Nat.sub (Nat.shiftLeft 1 h) 1)))
      (Nat.land (Nat.add (Nat.sub z.C s.C) (Nat.mul o (Nat.sub 0x4000 (Nat.add h 1)))) (Nat.mul o 0x4000)))

def loopN2 (o D : ℕ) (z s : St) : ℕ :=
  let h := Nat.div D 2
  Nat.lor (Nat.lor (Nat.lor (Nat.xor z.K s.K) (Nat.xor z.A s.A)) (Nat.xor z.L s.L))
    (Nat.lor (Nat.land (Nat.xor z.R s.R) (Nat.mul o (Nat.sub (Nat.shiftLeft 1 h) 1)))
      (Nat.land (Nat.sub (Nat.mul o (Nat.add 0x4000 (Nat.sub (Nat.sub D h) 1))) (Nat.sub z.C s.C)) (Nat.mul o 0x4000)))

/-- One in every lane that repeats after `D` steps, in one of the two directions. -/
def loopD (S1 full1 o D : ℕ) (z s : St) : ℕ :=
  Nat.xor o (Nat.land (nz S1 full1 o (loopN1 o D z s)) (nz S1 full1 o (loopN2 o D z s)))

def loops (S1 full1 o : ℕ) (g : ℕ → St) (z : St) : List ℕ → ℕ
  | [] => 0
  | D :: Ds => Nat.lor (loopD S1 full1 o D z (g D)) (loops S1 full1 o g z Ds)

theorem or_zero {a b : ℕ} (h : Nat.lor a b = 0) : a = 0 ∧ b = 0 := Nat.or_eq_zero_iff.mp h

theorem xor_zero {a b : ℕ} (h : Nat.xor a b = 0) : a = b := Nat.xor_eq_zero_iff.mp h

theorem land_mask {x y h : ℕ} (e : Nat.land (Nat.xor x y) (Nat.mul 1 (Nat.sub (Nat.shiftLeft 1 h) 1)) = 0) :
    x % 2^h = y % 2^h := by
  have e' : (x ^^^ y) &&& (1 * (1 <<< h - 1)) = 0 := e
  rw [Nat.one_mul, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow] at e'
  exact Nat.xor_eq_zero_iff.mp e'

theorem low_bit {x : ℕ} (hx : x < 0x8000) (e : Nat.land x (Nat.mul 1 0x4000) = 0) : x < 0x4000 := by
  by_contra h
  have t : x.testBit 14 = true := by
    have : x / 2^14 = 1 := by omega
    rw [Nat.testBit_eq_decide_div_mod_eq, this]
    rfl
  have e' : x &&& 0x4000 = 0 := e
  have := congrArg (fun y => Nat.testBit y 14) e'
  simp only [Nat.testBit_and, t, Nat.zero_testBit, Bool.true_and] at this
  exact absurd this (by decide)

theorem nz_lane {S1 x : ℕ} (hx : x < 2^S1) (h : nz S1 (2^S1-1) 1 x = 0) : x = 0 := by
  by_contra h0
  have e : ((x + 1 * (2^S1-1)) >>> S1) &&& 1 = 0 := h
  have p := Nat.two_pow_pos S1
  rw [Nat.shiftRight_eq_div_pow, Nat.one_mul, show x + (2^S1-1) = (x-1) + 2^S1 by omega,
    Nat.add_div_right _ p, Nat.div_eq_of_lt (by omega)] at e
  exact absurd e (by decide)

/-- What a lane of `loopD` proves. -/
theorem loop_lane {S t i D : ℕ} (tb : Program 5) {z s : St} {cz cs : NC}
    (hD : 0 < D) (tC : t < 0x2000) (eT : t = i + D) (bz : Bd t z)
    (rz : Rel z (some cz)) (rs : Rel s (some cs)) (ns : nrun tb i nstart = some cs) (nz' : nrun tb D cs = some cz)
    (N1 : loopN1 1 D z s < 2^(S-1)) (N2 : loopN2 1 D z s < 2^(S-1))
    (ok : loopD (S-1) (2^(S-1)-1) 1 D z s ≠ 0) : TB tb := by
  obtain ⟨zK, zA, zL, zR, zC⟩ := rz
  obtain ⟨sK, sA, sL, sR, sC⟩ := rs
  have mono := count_mono D _ _ nz'
  have capz : cz.c ≤ t := zC ▸ bz.C
  have st : ∀ {a b : Fin 5}, (2 : ℕ)^a.val = 2^b.val → a = b := fun h => Fin.ext (Nat.pow_right_injective le_rfl h)
  have two : nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D z s) = 0 ∨ nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D z s) = 0 := by
    by_contra hh
    push Not at hh
    have a1 : nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D z s) ≤ 1 := Nat.and_le_right
    have a2 : nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D z s) ≤ 1 := Nat.and_le_right
    have b1 : nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D z s) = 1 := by omega
    have b2 : nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D z s) = 1 := by omega
    apply ok
    rw [loopD, b1, b2]
    decide
  have eh : Nat.div D 2 = D / 2 := rfl
  rcases two with h | h
  · have e := nz_lane N1 h
    obtain ⟨e1, e2⟩ := or_zero e
    obtain ⟨e1, eR⟩ := or_zero e1
    obtain ⟨eK, eA⟩ := or_zero e1
    obtain ⟨eL, eC⟩ := or_zero e2
    have hc : (z.C - s.C) + (1 * (0x4000 - (D/2+1))) < 0x4000 := by
      refine low_bit ?_ eC
      change (z.C - s.C) + (1 * (0x4000 - (D/2+1))) < 0x8000
      have := bz.C
      omega
    refine loop_sound (h := D/2) hD ns nz' (st ?_) (Fin.ext ?_) ?_ ?_ (by rw [← zC, ← sC]; omega) (by omega)
    · rw [← sK, ← zK]; exact (xor_zero eK).symm
    · rw [← sA, ← zA]; exact (xor_zero eA).symm
    · rw [← sR, ← zR]; exact (xor_zero eR).symm
    · rw [← sL, ← zL]; exact (land_mask eL).symm
  · have e := nz_lane N2 h
    obtain ⟨e1, e2⟩ := or_zero e
    obtain ⟨e1, eL⟩ := or_zero e1
    obtain ⟨eK, eA⟩ := or_zero e1
    obtain ⟨eR, eC⟩ := or_zero e2
    have hc : (1 * (0x4000 + ((D - D/2) - 1))) - (z.C - s.C) < 0x4000 := by
      refine low_bit ?_ eC
      change (1 * (0x4000 + ((D - D/2) - 1))) - (z.C - s.C) < 0x8000
      omega
    refine loop_sound' (h := D/2) hD ns nz' (st ?_) (Fin.ext ?_) ?_ ?_ (by rw [← zC, ← sC]; omega) (by omega)
    · rw [← sK, ← zK]; exact (xor_zero eK).symm
    · rw [← sA, ← zA]; exact (xor_zero eA).symm
    · rw [← sL, ← zL]; exact (xor_zero eL).symm
    · rw [← sR, ← zR]; exact (land_mask eR).symm

theorem lor_lt {a b k : ℕ} (ha : a < 2^k) (hb : b < 2^k) : Nat.lor a b < 2^k := Nat.or_lt_two_pow ha hb
theorem lxor_lt {a b k : ℕ} (ha : a < 2^k) (hb : b < 2^k) : Nat.xor a b < 2^k := Nat.xor_lt_two_pow ha hb
theorem lland_lt {a b k : ℕ} (hb : b < 2^k) : Nat.land a b < 2^k := lt_of_le_of_lt Nat.and_le_right hb
theorem lland_lt' {a b k : ℕ} (ha : a < 2^k) : Nat.land a b < 2^k := lt_of_le_of_lt Nat.and_le_left ha

theorem loopN_lt {S t u D : ℕ} (hS : 63 ≤ S) (tS : t < S) (uS : u < S) {z s : St} (bz : Bd t z) (bs : Bd u s) :
    loopN1 1 D z s < 2^(S-1) ∧ loopN2 1 D z s < 2^(S-1) := by
  have p : 2^15 ≤ 2^(S-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have pt : 2^t ≤ 2^(S-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have pu : 2^u ≤ 2^(S-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have k1 : z.K < 2^(S-1) := by have := bz.K; omega
  have k2 : s.K < 2^(S-1) := by have := bs.K; omega
  have a1 : z.A < 2^(S-1) := by have := bz.A; omega
  have a2 : s.A < 2^(S-1) := by have := bs.A; omega
  have k := lxor_lt k1 k2
  have a := lxor_lt a1 a2
  have l := lxor_lt (k := S-1) (lt_of_lt_of_le bz.L pt) (lt_of_lt_of_le bs.L pu)
  have r := lxor_lt (k := S-1) (lt_of_lt_of_le bz.R pt) (lt_of_lt_of_le bs.R pu)
  have q : Nat.mul 1 0x4000 < 2^(S-1) := by change 1 * 0x4000 < _; omega
  exact ⟨lor_lt (lor_lt (lor_lt k a) r) (lor_lt (lland_lt' l) (lland_lt q)),
    lor_lt (lor_lt (lor_lt k a) l) (lor_lt (lland_lt' r) (lland_lt q))⟩

section Pack
variable {S n : ℕ} (hS : 63 ≤ S)
include hS

theorem nz_pk {f : ℕ → ℕ} (hf : ∀ i, f i < 2^(S-1)) :
    nz (S-1) (2^(S-1)-1) (pk S (fun _ => 1) n) (pk S f n) = pk S (fun i => nz (S-1) (2^(S-1)-1) 1 (f i)) n := by
  have e : 2^S = 2 * 2^(S-1) := by
    conv_lhs => rw [show S = (S-1)+1 by omega, Nat.pow_succ]
    ring
  change ((pk S f n + pk S (fun _ => 1) n * (2^(S-1)-1)) >>> (S-1)) &&& pk S (fun _ => 1) n = _
  rw [pk_mul, pk_add, pk_shr_land (by omega) (fun i => ?_) (fun _ => ?_)]
  · rfl
  · have := hf i; omega
  · rw [show S - (S-1) = 1 by omega]; decide

omit hS in
theorem lor_pk (pos : 0 < S) {f g : ℕ → ℕ} (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) :
    Nat.lor (pk S f n) (pk S g n) = pk S (fun i => Nat.lor (f i) (g i)) n := pk_lor pos hf hg n

omit hS in
theorem land_pk (pos : 0 < S) {f g : ℕ → ℕ} (hf : ∀ i, f i < 2^S) (hg : ∀ i, g i < 2^S) :
    Nat.land (pk S f n) (pk S g n) = pk S (fun i => Nat.land (f i) (g i)) n := pk_land pos hf hg n

omit hS in
theorem add_pk (f g : ℕ → ℕ) :
    Nat.add (pk S f n) (pk S g n) = pk S (fun i => Nat.add (f i) (g i)) n := pk_add f g n

theorem loopN_pk {t u D : ℕ} (tS : t < S) (uS : u < S) (hD : D < S) (hS' : S ≤ 0x2000) {z s : ℕ → St}
    (bz : ∀ i, Bd t (z i)) (bs : ∀ i, Bd u (s i)) (mono : ∀ i, (s i).C ≤ (z i).C)
    (diff : ∀ i, (z i).C - (s i).C ≤ D) :
    loopN1 (pk S (fun _ => 1) n) D (pkS S n z) (pkS S n s) = pk S (fun i => loopN1 1 D (z i) (s i)) n ∧
    loopN2 (pk S (fun _ => 1) n) D (pkS S n z) (pkS S n s) = pk S (fun i => loopN2 1 D (z i) (s i)) n := by
  have p := p48 hS
  have pos : 0 < S := by omega
  have pt : 2^t ≤ 2^S := Nat.pow_le_pow_right (by decide) (by omega)
  have pu : 2^u ≤ 2^S := Nat.pow_le_pow_right (by decide) (by omega)
  have ph : 2^(D/2) ≤ 2^S := Nat.pow_le_pow_right (by decide) (by omega)
  have zK : ∀ i, (z i).K < 2^S := fun i => by have := (bz i).K; omega
  have zA : ∀ i, (z i).A < 2^S := fun i => by have := (bz i).A; omega
  have zL : ∀ i, (z i).L < 2^S := fun i => lt_of_lt_of_le (bz i).L pt
  have zR : ∀ i, (z i).R < 2^S := fun i => lt_of_lt_of_le (bz i).R pt
  have sK : ∀ i, (s i).K < 2^S := fun i => by have := (bs i).K; omega
  have sA : ∀ i, (s i).A < 2^S := fun i => by have := (bs i).A; omega
  have sL : ∀ i, (s i).L < 2^S := fun i => lt_of_lt_of_le (bs i).L pu
  have sR : ∀ i, (s i).R < 2^S := fun i => lt_of_lt_of_le (bs i).R pu
  have eK : Nat.xor (pk S (fun i => (z i).K) n) (pk S (fun i => (s i).K) n) =
      pk S (fun i => Nat.xor (z i).K (s i).K) n := pk_xor pos zK sK n
  have eA : Nat.xor (pk S (fun i => (z i).A) n) (pk S (fun i => (s i).A) n) =
      pk S (fun i => Nat.xor (z i).A (s i).A) n := pk_xor pos zA sA n
  have eL : Nat.xor (pk S (fun i => (z i).L) n) (pk S (fun i => (s i).L) n) =
      pk S (fun i => Nat.xor (z i).L (s i).L) n := pk_xor pos zL sL n
  have eR : Nat.xor (pk S (fun i => (z i).R) n) (pk S (fun i => (s i).R) n) =
      pk S (fun i => Nat.xor (z i).R (s i).R) n := pk_xor pos zR sR n
  have eC : Nat.sub (pk S (fun i => (z i).C) n) (pk S (fun i => (s i).C) n) =
      pk S (fun i => Nat.sub (z i).C (s i).C) n := pk_sub _ _ _ fun i _ => mono i
  have eo : ∀ c, Nat.mul (pk S (fun _ => 1) n) c = pk S (fun _ => Nat.mul 1 c) n := fun c => pk_mul _ _ _
  have xK : ∀ i, Nat.xor (z i).K (s i).K < 2^S := fun i => lxor_lt (zK i) (sK i)
  have xA : ∀ i, Nat.xor (z i).A (s i).A < 2^S := fun i => lxor_lt (zA i) (sA i)
  have xL : ∀ i, Nat.xor (z i).L (s i).L < 2^S := fun i => lxor_lt (zL i) (sL i)
  have xR : ∀ i, Nat.xor (z i).R (s i).R < 2^S := fun i => lxor_lt (zR i) (sR i)
  have m1 : ∀ _ : ℕ, Nat.mul 1 (Nat.sub (Nat.shiftLeft 1 (Nat.div D 2)) 1) < 2^S := fun _ => by
    change 1 * (1 <<< (D/2) - 1) < 2^S
    rw [Nat.one_shiftLeft]
    have := Nat.two_pow_pos (D/2)
    omega
  have m2 : ∀ _ : ℕ, Nat.mul 1 0x4000 < 2^S := fun _ => by change 1 * 0x4000 < _; omega
  have lK := fun i => lor_lt (xK i) (xA i)
  have e1 : Nat.lor (pk S (fun i => Nat.xor (z i).K (s i).K) n) (pk S (fun i => Nat.xor (z i).A (s i).A) n) =
      pk S (fun i => Nat.lor (Nat.xor (z i).K (s i).K) (Nat.xor (z i).A (s i).A)) n := pk_lor pos xK xA n
  have hd : Nat.div D 2 = D / 2 := rfl
  constructor
  · have c1 : ∀ i, Nat.add (Nat.sub (z i).C (s i).C) (Nat.mul 1 (Nat.sub 0x4000 (Nat.add (Nat.div D 2) 1))) < 2^S := by
      intro i
      have := diff i
      change ((z i).C - (s i).C) + 1 * (0x4000 - (D/2 + 1)) < 2^S
      omega
    have w1 := fun i => lland_lt' (b := Nat.mul 1 (Nat.sub (Nat.shiftLeft 1 (Nat.div D 2)) 1)) (xL i)
    have w2 := fun i => lland_lt (a := Nat.add (Nat.sub (z i).C (s i).C) (Nat.mul 1 (Nat.sub 0x4000 (Nat.add (Nat.div D 2) 1)))) (m2 i)
    simp only [loopN1, pkS]
    rw [eK, eA, eR, eL, eC, e1, eo, eo, eo, lor_pk pos lK xR, land_pk pos xL m1, add_pk, land_pk pos c1 m2,
      lor_pk pos w1 w2, lor_pk pos (fun i => lor_lt (lK i) (xR i)) (fun i => lor_lt (w1 i) (w2 i))]
  · have c1 : ∀ i, Nat.sub (Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1))) (Nat.sub (z i).C (s i).C) < 2^S := by
      intro i
      change (1 * (0x4000 + (D - D/2 - 1))) - ((z i).C - (s i).C) < 2^S
      omega
    have sb : ∀ i, i < n → Nat.sub (z i).C (s i).C ≤ Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1)) := by
      intro i _
      have := diff i
      change (z i).C - (s i).C ≤ 1 * (0x4000 + (D - D/2 - 1))
      omega
    have w1 := fun i => lland_lt' (b := Nat.mul 1 (Nat.sub (Nat.shiftLeft 1 (Nat.div D 2)) 1)) (xR i)
    have w2 := fun i => lland_lt (a := Nat.sub (Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1))) (Nat.sub (z i).C (s i).C)) (m2 i)
    have s1 : Nat.sub (pk S (fun _ => Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1))) n)
        (pk S (fun i => Nat.sub (z i).C (s i).C) n) =
        pk S (fun i => Nat.sub (Nat.mul 1 (Nat.add 0x4000 (Nat.sub (Nat.sub D (Nat.div D 2)) 1))) (Nat.sub (z i).C (s i).C)) n :=
      pk_sub (S := S) _ _ n sb
    simp only [loopN2, pkS]
    rw [eK, eA, eR, eL, eC, e1, eo, eo, eo, s1, lor_pk pos lK xL, land_pk pos xR m1, land_pk pos c1 m2, lor_pk pos w1 w2,
      lor_pk pos (fun i => lor_lt (lK i) (xL i)) (fun i => lor_lt (w1 i) (w2 i))]

end Pack

end BB5.Engine


/-! The batch check: all twenty successors of many partial tables are decided at once. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Code of a table: 42 bits for scanned symbol 0, 42 bits for scanned symbol 1. -/
def enc (tb : Program 5) : ℕ := pk 6 (rowv tb none 0) 7 + 2^42 * pk 6 (rowv tb none 1) 7

/-- Every table with code `w` and at most `c` open entries is decided. -/
def Good (c w : ℕ) : Prop := ∀ tb : Program 5, enc tb = w % 2^84 → (holes tb).card ≤ c → TB tb

/-- Successor number `m`: next state `m/4`, written symbol `m/2 % 2`, odd numbers move right. -/
def mvm (m : ℕ) : Move 5 := ⟨Fin.ofNat 5 (m/4), Fin.ofNat 2 (m/2), Nat.beq (m%2) 0⟩

def mvf (m : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.mod (Nat.div m 2) 2) (Nat.mul 64 (Nat.sub 1 (Nat.mod m 2))))
    (Nat.add (Nat.shiftLeft 1 (Nat.mul 6 (Nat.add 2 (Nat.div m 4)))) 0x40000000000)

def ind (k m : ℕ) : ℕ := bif Nat.ble k m && Nat.blt m (Nat.add k 4) then 1 else 0

def vec (S : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => Nat.add (vec S f m) (Nat.shiftLeft (f m) (Nat.mul S m))

def pA (p A c m : ℕ) : ℕ := Nat.land (Nat.shiftRight A c) (Nat.mul p m)

def tabs (r mv t h : ℕ) : ℕ := Nat.add (Nat.mul t r) (Nat.mul h mv)

def wf (p A t0 t1 h0 h1 : ℕ) : Bool :=
  Nat.beq (Nat.land (Nat.shiftRight (Nat.add (pA p A 84 1023) (Nat.mul p 1023)) 10) p) p &&
  Nat.beq (Nat.land (Nat.sub (pA p A 84 1023) p) (pA p A 84 1023)) 0 &&
  Nat.beq (Nat.land t0 (Nat.mul h0 0x1041041041)) 0 && Nat.beq (Nat.land t1 (Nat.mul h1 0x1041041041)) 0

/-- Entries and targets that use one of the states `s`, `s+1`, and an open key there. -/
def halfMask (s : ℕ) : ℕ := (3 * 2^s) * 0x1041041041 ||| (31 * 2^(6*(2+s)) + 31 * 2^(6*(3+s)))
def useMask (s : ℕ) : ℕ := halfMask s + 2^42 * halfMask s + 2^84 * (3 * 2^s + 32 * (3 * 2^s))
def symOK (p A Y m : ℕ) : Bool := Nat.beq (Nat.land Y p) Y && Nat.beq (Nat.land A (Nat.mul Y m)) 0

/-- Code and key multiplier of table `i` in an array with 96 bits per table. -/
def wcode (a i : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (Nat.mul 96 i)) 0x1000000000000000000000
def wkey (a i : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (Nat.add (Nat.mul 96 i) 84)) 1024
def wmul (a i : ℕ) : ℕ := Nat.add (Nat.mod (wkey a i) 32) (Nat.mul 0x40000000000 (Nat.div (wkey a i) 32))
def plc (m : ℕ) : ℕ := Nat.sub (mvf m) 0x40000000000

/-- Passed successors: per parent the numbers of its passed successors. -/
abbrev PL := List (ℕ × List ℕ)
/-- Passed successors, first position in the target array, target array. -/
abbrev Pass := PL × ℕ × ℕ

def pass20 (a B i : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | m :: ms, j => Nat.blt m 20 && Nat.beq (Nat.add (wcode a i) (Nat.mul (plc m) (wmul a i))) (wcode B j) &&
      pass20 a B i ms (Nat.succ j)

def passL (a B : ℕ) : PL → ℕ → Bool
  | [], _ => true
  | x :: xs, j => pass20 a B x.1 x.2 j && passL a B xs (Nat.add j x.2.length)

def total : PL → ℕ
  | [] => 0
  | x :: xs => Nat.add x.2.length (total xs)

def lanes20 (S : ℕ) : List ℕ → ℕ
  | [] => 0
  | m :: ms => Nat.lor (Nat.shiftLeft 1 (Nat.mul S m)) (lanes20 S ms)

def pmask1 (S : ℕ) : PL → ℕ
  | [] => 0
  | x :: xs => Nat.lor (Nat.shiftLeft (lanes20 S x.2) (Nat.mul (Nat.mul S 20) x.1)) (pmask1 S xs)

def passes (a : ℕ) : List Pass → Bool
  | [] => true
  | q :: ps => passL a q.2.2 q.1 q.2.1 && passes a ps

def pmask (S : ℕ) : List Pass → ℕ
  | [] => 0
  | q :: ps => Nat.lor (pmask1 S q.1) (pmask S ps)

def chk (S T N : ℕ) (last : Bool) (Ds : List ℕ) (a Y3 Y2 : ℕ) (ps : List Pass) : Bool :=
  let W := Nat.mul S 20
  let A := vec W (lane 96 a) N
  let n := Nat.mul 20 N
  let o := ones S n
  let p := ones W N
  let t0 := pA p A 0 0x3ffffffffff
  let t1 := pA p A 42 0x3ffffffffff
  let h0 := pA p A 84 31
  let h1 := pA p A 89 31
  let r := ones S 20
  let mv := vec S mvf 20
  let T0 := tabs r mv t0 h0
  let T1 := tabs r mv t1 h1
  let H := hist (step (Nat.sub (Nat.shiftLeft 1 S) 1) T0 (Nat.xor T0 T1) o (Nat.mul o 0x7df7df7df7df)
    (Nat.mul o 0x1041041) (Nat.mul o 31)) T ⟨o, 0, 0, 0, 0, 0⟩ []
  let z := get H 0
  let al := bitAt o (Nat.add z.K (Nat.mul o 31)) 5
  let lp := Nat.land al (loops (Nat.sub S 1) (Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1) o (get H) z Ds)
  let ok0 := bif last then Nat.lor lp (Nat.sub o al) else lp
  Nat.ble 63 S && Nat.ble S 0x2000 && Nat.blt T S && Ds.all (fun D => Nat.ble 1 D && Nat.ble D T) &&
  wf p A t0 t1 h0 h1 &&
  Nat.beq (Nat.land (Nat.shiftRight z.M 47) p) p &&
  symOK p A Y3 (useMask 3) && symOK p A Y2 (useMask 2) && passes a ps &&
  Nat.beq (Nat.lor (Nat.lor ok0 (Nat.lor (Nat.mul Y3 (vec S (ind 16) 20)) (Nat.mul Y2 (vec S (ind 12) 20))))
    (pmask S ps)) o

/-! ### Small facts -/

theorem vec_eq (S : ℕ) (f : ℕ → ℕ) (n : ℕ) : vec S f n = pk S f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [vec, ih, pk_split]
    change pk S f n + f n <<< (S*n) = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm (f n)]
    simp [pk]

theorem pk_zero (S n : ℕ) : pk S (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pk, ih]; rfl

theorem pk_eq_zero {S : ℕ} {f : ℕ → ℕ} {n : ℕ} (h : pk S f n = 0) : ∀ i, i < n → f i = 0 := by
  induction n generalizing f with
  | zero => intro i hi; omega
  | succ n ih =>
    rw [pk] at h
    have h0 : f 0 = 0 := by omega
    have h1 : 2^S * pk S (fun i => f (i+1)) n = 0 := by omega
    have h2 : pk S (fun i => f (i+1)) n = 0 := by
      rcases Nat.mul_eq_zero.mp h1 with e | e
      · have := Nat.two_pow_pos S; omega
      · exact e
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact ih h2 i (by omega)

theorem lane_bit {S : ℕ} {f : ℕ → ℕ} (hS : 0 < S) (hf : ∀ i, f i < 2^S) (n x : ℕ) :
    (pk S f n).testBit (S*x) = (decide (x < n) && (f x).testBit 0) := by
  rw [testBit_pk hS hf, Nat.mul_div_cancel_left _ hS, Nat.mul_mod_right]

theorem all_mvm (m : Move 5) : ∃ k, k < 20 ∧ mvm k = m := by
  obtain ⟨q, w, d⟩ := m
  refine ⟨4*q.val + 2*w.val + (if d then 0 else 1), ?_, ?_⟩
  · have := q.isLt; have := w.isLt; split <;> omega
  · fin_cases q <;> fin_cases w <;> cases d <;> rfl

theorem mvf_eq : ∀ m : Fin 20, ∀ q : Fin 5,
    2^q.val * mvf m.val = pk 6 (fun c => eb true (some (mvm m.val)) c * 2^q.val) 8 := by decide +kernel

theorem mvf_lt : ∀ m : Fin 20, mvf m.val < 2^43 := by decide +kernel

theorem mark_plane (mk : Bool) (e : Option (Move 5)) (c : ℕ) (hc : c ≠ 7) : eb mk e c = eb false e c := by
  unfold eb
  simp [hc]

theorem rowv_mark (tb : Program 5) (h : Option (Key 5)) (a : Symbol) (c : ℕ) (hc : c < 7) :
    rowv tb h a c = rowv tb none a c := by
  have hc' : c ≠ 7 := by omega
  unfold rowv
  simp only [mark_plane _ _ c hc']

theorem rowv_top (tb : Program 5) (a : Symbol) : rowv tb none a 7 = 0 := by simp [rowv, eb]

theorem hwm_none (tb : Program 5) (a : Symbol) : hwm tb none a = pk 6 (rowv tb none a) 7 := by
  rw [hwm, show (8 : ℕ) = 7 + 1 from rfl, pk_split]
  simp [pk, rowv_top]

theorem row_add {tb : Program 5} {q : Fin 5} {a : Symbol} (hole : tb.get (q, a) = none) (m : Move 5) (c : ℕ) :
    rowv tb none a c + eb true (some m) c * 2^q.val = rowv (((q, a), m) :: tb) (some (q, a)) a c := by
  have z : eb false none c = 0 := by unfold eb; split <;> rfl
  fin_cases q
  all_goals
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hole ⊢
    simp [rowv, Program.get, hole, z, Prod.ext_iff]
    try omega

theorem row_other {tb : Program 5} {q : Fin 5} {a b : Symbol} (hab : b ≠ a) (m : Move 5) (c : ℕ) :
    rowv (((q, a), m) :: tb) (some (q, a)) b c = rowv tb none b c := by
  have e : ∀ q' : Fin 5, ((some (q, a) : Option (Key 5)) = some (q', b)) = False := fun q' => by
    simp only [Option.some.injEq, Prod.mk.injEq, eq_iff_iff, iff_false, not_and]
    exact fun _ h => hab h.symm
  have g : ∀ q' : Fin 5, Program.get (((q, a), m) :: tb) (q', b) = tb.get (q', b) := fun q' => by
    simp [Program.get, hab]
  unfold rowv
  simp only [e, g, decide_false, reduceCtorEq]

/-- The lane word of successor `m`. -/
theorem child_word {tb : Program 5} {q : Fin 5} {a : Symbol} (hole : tb.get (q, a) = none) (b : Symbol) (m : Fin 20) :
    pk 6 (rowv tb none b) 7 * 1 + (if b = a then 2^q.val else 0) * mvf m.val =
      hwm (((q, a), mvm m.val) :: tb) (some (q, a)) b := by
  rw [Nat.mul_one, ← hwm_none]
  by_cases e : b = a
  · subst e
    rw [if_pos rfl, mvf_eq, hwm, pk_add, hwm]
    exact pk_congr fun c _ => row_add hole _ c
  · rw [if_neg e, Nat.zero_mul, Nat.add_zero, hwm, hwm]
    exact pk_congr fun c _ => (row_other e _ c).symm

theorem rowv_bit {tb : Program 5} {q : Fin 5} {a : Symbol} {m : Move 5} (e : tb.get (q, a) = some m) :
    (rowv tb none a (2 + m.state.val)).testBit q.val = true := by
  have h := congrArg (fun x => Nat.testBit x q.val) (rowv_sel tb none a (2 + m.state.val) q)
  have hs := m.state.isLt
  have he : eb (decide ((none : Option (Key 5)) = some (q, a))) (tb.get (q, a)) (2 + m.state.val) = 1 := by
    rw [e, eb, if_neg (by omega)]
    simp only
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  simp only [he, Nat.one_mul, Nat.testBit_and, Nat.testBit_two_pow_self, Bool.true_and] at h
  exact h

theorem enc_bit {tb : Program 5} {q : Fin 5} {a : Symbol} {m : Move 5} (e : tb.get (q, a) = some m) :
    (enc tb).testBit (42 * a.val + (6 * (2 + m.state.val) + q.val)) = true := by
  have hs := m.state.isLt
  have hq := q.isLt
  have b0 : pk 6 (rowv tb none 0) 7 < 2^42 := pk_lt (S := 6) (fun c => (rowv_lt tb none 0 c).trans (by decide)) 7
  have key : ∀ x : Symbol, tb.get (q, x) = some m →
      (pk 6 (rowv tb none x) 7).testBit (6 * (2 + m.state.val) + q.val) = true := by
    intro x ex
    rw [testBit_pk (by decide) (fun c => (rowv_lt tb none x c).trans (by decide)),
      show (6 * (2 + m.state.val) + q.val) / 6 = 2 + m.state.val by omega,
      show (6 * (2 + m.state.val) + q.val) % 6 = q.val by omega, rowv_bit ex]
    simp
    omega
  rw [enc, Nat.add_comm, Nat.testBit_two_pow_mul_add _ b0]
  rcases (by omega : a.val = 0 ∨ a.val = 1) with h | h
  · have : a = 0 := Fin.ext h
    subst this
    rw [if_pos (by simp; omega)]
    simpa using key 0 e
  · have : a = 1 := Fin.ext h
    subst this
    rw [if_neg (by simp)]
    simpa using key 1 e

theorem enc_low (tb : Program 5) : enc tb % 2^42 = pk 6 (rowv tb none 0) 7 ∧ enc tb / 2^42 = pk 6 (rowv tb none 1) 7 := by
  have b0 : pk 6 (rowv tb none 0) 7 < 2^42 := pk_lt (S := 6) (fun c => (rowv_lt tb none 0 c).trans (by decide)) 7
  unfold enc
  omega

theorem onehot : ∀ x : Fin 1024, ((x.val + 1023) >>> 10) &&& 1 = 1 → (x.val - 1) &&& x.val = 0 →
    ∃ q : Fin 5, ∃ a : Symbol, x.val = 2^(q.val + 5*a.val) := by decide +kernel

theorem rep7_bit : ∀ q s : Fin 5, Nat.testBit (2^q.val * 0x1041041041) (6 * (2 + s.val) + q.val) = true := by
  decide +kernel

theorem use3 : ∀ q s : Fin 5, ∀ a : Symbol, (q = 3 ∨ q = 4 ∨ s = 3 ∨ s = 4) →
    Nat.testBit (useMask 3) (42 * a.val + (6 * (2 + s.val) + q.val)) = true := by decide +kernel
theorem use2 : ∀ q s : Fin 5, ∀ a : Symbol, (q = 2 ∨ q = 3 ∨ s = 2 ∨ s = 3) →
    Nat.testBit (useMask 2) (42 * a.val + (6 * (2 + s.val) + q.val)) = true := by decide +kernel
theorem use3h : ∀ q : Fin 5, ∀ a : Symbol, (q = 3 ∨ q = 4) →
    Nat.testBit (useMask 3) (84 + (q.val + 5 * a.val)) = true := by decide +kernel
theorem use2h : ∀ q : Fin 5, ∀ a : Symbol, (q = 2 ∨ q = 3) →
    Nat.testBit (useMask 2) (84 + (q.val + 5 * a.val)) = true := by decide +kernel

theorem swap3 : ∀ m : Fin 20, 16 ≤ m.val → symMove (Equiv.swap 3 4) (mvm m.val) = mvm (m.val - 4) := by decide +kernel
theorem swap2 : ∀ m : Fin 20, 12 ≤ m.val → m.val < 16 → symMove (Equiv.swap 2 3) (mvm m.val) = mvm (m.val - 4) := by
  decide +kernel

theorem land_bit {x y j : ℕ} (h : Nat.land x y = 0) (hx : x.testBit j = true) (hy : y.testBit j = true) : False := by
  have h' : x &&& y = 0 := h
  have := congrArg (fun z => Nat.testBit z j) h'
  simp [Nat.testBit_and, hx, hy] at this

theorem mod_bit {w e j : ℕ} (h : e = w % 2^84) (hj : j < 84) (b : e.testBit j = true) : w.testBit j = true := by
  rw [h, Nat.testBit_mod_two_pow] at b
  simpa [hj] using b

/-! ### Packs of the registers -/

section Pack
variable {S : ℕ} (hS : 63 ≤ S)

theorem pA_pk {W N c m : ℕ} (w : ℕ → ℕ) (hw : ∀ i, w i < 2^W) (hc : c < W) (hm : m < 2^(W-c)) :
    pA (pk W (fun _ => 1) N) (pk W w N) c m = pk W (fun i => (w i >>> c) &&& m) N := by
  have e : pk W (fun _ => 1) N * m = pk W (fun _ => m) N := by rw [pk_mul]; simp
  change (pk W w N >>> c) &&& (pk W (fun _ => 1) N * m) = _
  rw [e]
  exact pk_shr_land hc hw (fun _ => hm) N

/-- Lane words of all successors. -/
def tau (w : ℕ → ℕ) (c h x : ℕ) : ℕ :=
  ((w (x/20) >>> c) &&& 0x3ffffffffff) * 1 + ((w (x/20) >>> h) &&& 31) * mvf (x%20)

theorem tau_lt (w : ℕ → ℕ) (c h x : ℕ) : tau w c h x < 2^48 := by
  have h1 : (w (x/20) >>> c) &&& 0x3ffffffffff ≤ 0x3ffffffffff := Nat.and_le_right
  have h2 : (w (x/20) >>> h) &&& 31 ≤ 31 := Nat.and_le_right
  have h3 := mvf_lt ⟨x%20, Nat.mod_lt _ (by decide)⟩
  have h4 : ((w (x/20) >>> h) &&& 31) * mvf (x%20) ≤ 31 * (2^42 + 2^37) := by
    refine Nat.mul_le_mul h2 ?_
    have : ∀ m : Fin 20, mvf m.val ≤ 2^42 + 2^37 := by decide +kernel
    exact this ⟨x%20, Nat.mod_lt _ (by decide)⟩
  unfold tau
  omega

theorem tabs_pk (N : ℕ) (w : ℕ → ℕ) (c h : ℕ) :
    tabs (pk S (fun _ => 1) 20) (vec S mvf 20) (pk (S*20) (fun i => (w i >>> c) &&& 0x3ffffffffff) N)
      (pk (S*20) (fun i => (w i >>> h) &&& 31) N) = pk S (tau w c h) (20*N) := by
  rw [vec_eq]
  change pk (S*20) _ N * pk S _ 20 + pk (S*20) _ N * pk S _ 20 = _
  rw [pk_spread _ _ _ _ (by decide), pk_spread _ _ _ _ (by decide), pk_add]
  rfl

include hS

theorem iter_pk {n : ℕ} {t0 tx : ℕ → ℕ} (h0 : ∀ i, t0 i < 2^48) (hx : ∀ i, tx i < 2^48) (k : ℕ) (hk : k ≤ S) :
    (step (2^S-1) (pk S t0 n) (pk S tx n) (pk S (fun _ => 1) n) (pk S (fun _ => 0x7df7df7df7df) n)
      (pk S (fun _ => 0x1041041) n) (pk S (fun _ => 31) n))^[k] (pkS S n fun _ => init1) =
      pkS S n fun i => (lstep S (t0 i) (tx i))^[k] init1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih (by omega),
      step_pk hS (t := k) (by omega) h0 hx (fun i => run_bd k (by omega))]
    simp only [Function.iterate_succ_apply']

omit hS in
theorem count_step {t : ℕ} (t0 tx : ℕ) (s : St) (_ : Bd t s) :
    s.C ≤ (lstep S t0 tx s).C ∧ (lstep S t0 tx s).C ≤ s.C + 1 := by
  have := bitAt_le (look t0 tx 0x7df7df7df7df s.K s.A) 11
  constructor
  · exact Nat.le_add_right _ _
  · exact Nat.add_le_add_left this _

theorem count_iter (t0 tx : ℕ) (i D : ℕ) (h : i + D ≤ S) :
    ((lstep S t0 tx)^[i] init1).C ≤ ((lstep S t0 tx)^[i+D] init1).C ∧
    ((lstep S t0 tx)^[i+D] init1).C ≤ ((lstep S t0 tx)^[i] init1).C + D := by
  induction D with
  | zero => exact ⟨le_rfl, le_rfl⟩
  | succ D ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    obtain ⟨c, d⟩ := count_step (S := S) t0 tx _ (run_bd (S := S) (t0 := t0) (tx := tx) (i+D) (by omega))
    rw [show i + (D+1) = (i+D)+1 by omega, Function.iterate_succ_apply']
    omega

theorem loops_pk {n T : ℕ} (hT : T < S) (hS' : S ≤ 0x2000) (t0 tx : ℕ → ℕ) {g : ℕ → St} (Ds : List ℕ)
    (hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T)
    (hg : ∀ D ≤ T, g D = pkS S n fun i => (lstep S (t0 i) (tx i))^[T-D] init1) :
    loops (S-1) (2^(S-1)-1) (pk S (fun _ => 1) n) g (g 0) Ds =
      pk S (fun i => loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (t0 i) (tx i))^[T-D] init1)
        ((lstep S (t0 i) (tx i))^[T] init1) Ds) n ∧
    ∀ i, loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (t0 i) (tx i))^[T-D] init1)
        ((lstep S (t0 i) (tx i))^[T] init1) Ds < 2 := by
  have pos : 0 < S := by omega
  have two : 2 ≤ 2^S := by have := p48 hS; omega
  have one : 1 < 2^S := by omega
  induction Ds with
  | nil => exact ⟨(pk_zero S n).symm, fun _ => Nat.zero_lt_two⟩
  | cons D Ds ih =>
    obtain ⟨ih1, ih2⟩ := ih fun D' h => hD D' (List.mem_cons_of_mem _ h)
    obtain ⟨d1, d2⟩ := hD D List.mem_cons_self
    let z : ℕ → St := fun i => (lstep S (t0 i) (tx i))^[T] init1
    let s : ℕ → St := fun i => (lstep S (t0 i) (tx i))^[T-D] init1
    have bz : ∀ i, Bd T (z i) := fun i => run_bd T (by omega)
    have bs : ∀ i, Bd (T-D) (s i) := fun i => run_bd (T-D) (by omega)
    have cnt : ∀ i, (s i).C ≤ (z i).C ∧ (z i).C ≤ (s i).C + D := fun i => by
      have := count_iter hS (t0 i) (tx i) (T-D) D (by omega)
      rwa [show T - D + D = T by omega] at this
    obtain ⟨e1, e2⟩ := loopN_pk hS (n := n) hT (by omega : T - D < S) (by omega : D < S) hS' bz bs
      (fun i => (cnt i).1) (fun i => by have := (cnt i).2; omega)
    have lt := fun i => loopN_lt (D := D) hS hT (by omega : T - D < S) (bz i) (bs i)
    have a1 : ∀ i, nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D (z i) (s i)) < 2 := fun i => Nat.lt_succ_of_le Nat.and_le_right
    have a2 : ∀ i, nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D (z i) (s i)) < 2 := fun i => Nat.lt_succ_of_le Nat.and_le_right
    have a4 : ∀ i, nz (S-1) (2^(S-1)-1) 1 (loopN1 1 D (z i) (s i)) &&& nz (S-1) (2^(S-1)-1) 1 (loopN2 1 D (z i) (s i)) < 2 :=
      fun i => lt_of_le_of_lt Nat.and_le_left (a1 i)
    have a3 : ∀ i, loopD (S-1) (2^(S-1)-1) 1 D (z i) (s i) < 2 := fun i =>
      Nat.xor_lt_two_pow (n := 1) (by decide : 1 < 2^1) (a4 i)
    have e : loopD (S-1) (2^(S-1)-1) (pk S (fun _ => 1) n) D (g 0) (g D) =
        pk S (fun i => loopD (S-1) (2^(S-1)-1) 1 D (z i) (s i)) n := by
      rw [hg 0 (by omega), hg D d2]
      change _ ^^^ (nz _ _ _ (loopN1 _ D (pkS S n z) (pkS S n s)) &&& nz _ _ _ (loopN2 _ D (pkS S n z) (pkS S n s))) = _
      rw [e1, e2, nz_pk hS (fun i => (lt i).1), nz_pk hS (fun i => (lt i).2),
        pk_land pos (fun i => (a1 i).trans_le two) (fun i => (a2 i).trans_le two),
        pk_xor pos (fun _ => one) (fun i => (a4 i).trans_le two)]
      rfl
    constructor
    · rw [loops, e, ih1]
      exact pk_lor pos (fun i => (a3 i).trans_le two) (fun i => (ih2 i).trans_le two) n
    · intro i
      exact Nat.or_lt_two_pow (n := 1) (a3 i) (ih2 i)

end Pack

theorem loops_mem {S1 full1 o : ℕ} {g : ℕ → St} {z : St} {Ds : List ℕ} (h : loops S1 full1 o g z Ds ≠ 0) :
    ∃ D ∈ Ds, loopD S1 full1 o D z (g D) ≠ 0 := by
  induction Ds with
  | nil => exact absurd rfl h
  | cons D Ds ih =>
    by_cases e : loopD S1 full1 o D z (g D) = 0
    · rw [loops, e, show ∀ x : ℕ, Nat.lor 0 x = x from fun x => Nat.zero_or x] at h
      obtain ⟨D', h1, h2⟩ := ih h
      exact ⟨D', List.mem_cons_of_mem _ h1, h2⟩
    · exact ⟨D, List.mem_cons_self, e⟩

theorem lanes20_mem {S : ℕ} {ms : List ℕ} {j : ℕ} (h : (lanes20 S ms).testBit j = true) : ∃ m ∈ ms, j = S*m := by
  induction ms with
  | nil => simp [lanes20] at h
  | cons m ms ih =>
    change ((1 <<< (S*m)) ||| lanes20 S ms).testBit j = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      exact ⟨m, List.mem_cons_self, (of_decide_eq_true h).symm⟩
    · obtain ⟨m', h1, h2⟩ := ih h
      exact ⟨m', List.mem_cons_of_mem _ h1, h2⟩

theorem pass20_mem {a B i : ℕ} {ms : List ℕ} {k m : ℕ} (ok : pass20 a B i ms k = true) (h : m ∈ ms) :
    m < 20 ∧ ∃ j, k ≤ j ∧ j < k + ms.length ∧ wcode a i + plc m * wmul a i = wcode B j := by
  induction ms generalizing k with
  | nil => cases h
  | cons y ys ih =>
    simp only [pass20, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at ok
    obtain ⟨⟨h0, h1⟩, rest⟩ := ok
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨h0, k, le_rfl, by simp, h1⟩
    · obtain ⟨h2, j, h3, h4, h5⟩ := ih rest h
      exact ⟨h2, j, by omega, by simp only [List.length_cons]; omega, h5⟩

theorem pass1_mem {S : ℕ} (hS : 0 < S) {a B : ℕ} {xs : PL} {k i m : ℕ} (ok : passL a B xs k = true) (hm : m < 20)
    (h : (pmask1 S xs).testBit (S*(20*i+m)) = true) :
    ∃ j, k ≤ j ∧ j < k + total xs ∧ wcode a i + plc m * wmul a i = wcode B j := by
  induction xs generalizing k with
  | nil => simp [pmask1] at h
  | cons y ys ih =>
    obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.mp ok
    change ((lanes20 S y.2 <<< (S*20*y.1)) ||| pmask1 S ys).testBit (S*(20*i+m)) = true at h
    have tot : total (y :: ys) = y.2.length + total ys := rfl
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at h
      obtain ⟨m', h1, h2⟩ := lanes20_mem h.2
      have ge : S*20*y.1 ≤ S*(20*i+m) := by simpa using h.1
      have e : S*(20*i+m) = S*(20*y.1+m') := by
        have : S*(20*y.1+m') = S*20*y.1 + S*m' := by ring
        omega
      have e := Nat.eq_of_mul_eq_mul_left hS e
      obtain ⟨h3, j, h4, h5, h6⟩ := pass20_mem o1 h1
      have i1 : y.1 = i := by omega
      have m1 : m' = m := by omega
      subst i1 m1
      exact ⟨j, h4, by omega, h6⟩
    · have o2 : passL a B ys (k + y.2.length) = true := o2
      obtain ⟨j, h1, h2, h3⟩ := ih o2 h
      exact ⟨j, by omega, by omega, h3⟩

theorem pass_mem {S : ℕ} (hS : 0 < S) {a : ℕ} {ps : List Pass} {i m : ℕ} (ok : passes a ps = true) (hm : m < 20)
    (h : (pmask S ps).testBit (S*(20*i+m)) = true) :
    ∃ q ∈ ps, ∃ j, q.2.1 ≤ j ∧ j < q.2.1 + total q.1 ∧ wcode a i + plc m * wmul a i = wcode q.2.2 j := by
  induction ps with
  | nil => simp [pmask] at h
  | cons q ps ih =>
    obtain ⟨o1, o2⟩ := Bool.and_eq_true_iff.mp ok
    change (pmask1 S q.1 ||| pmask S ps).testBit (S*(20*i+m)) = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨q, List.mem_cons_self, pass1_mem hS o1 hm h⟩
    · obtain ⟨q', h1, h2⟩ := ih o2 h
      exact ⟨q', List.mem_cons_of_mem _ h1, h2⟩

theorem rowv_mark7 (tb : Program 5) (q : Fin 5) (a b : Symbol) :
    rowv tb (some (q, a)) b 7 = if b = a then 2^q.val else 0 := by
  have e : ∀ q' : Fin 5, ((some (q, a) : Option (Key 5)) = some (q', b)) = (q = q' ∧ a = b) := fun q' => by
    simp only [Option.some.injEq, Prod.mk.injEq]
  unfold rowv
  simp only [e, eb, if_true]
  by_cases h : b = a
  · subst h
    fin_cases q <;> simp
  · have h' : ¬ a = b := fun x => h x.symm
    simp [h, h']

/-- The code of a successor is computed from the code of its parent. -/
theorem child_code {tb : Program 5} {q : Fin 5} {a : Symbol} (hole : tb.get (q, a) = none) (m : Fin 20) :
    enc (((q, a), mvm m.val) :: tb) = enc tb + plc m.val *
      ((if (0 : Symbol) = a then 2^q.val else 0) + 0x40000000000 * (if (1 : Symbol) = a then 2^q.val else 0)) := by
  have big : ∀ m : Fin 20, mvf m.val = plc m.val + 2^42 := by decide +kernel
  have key : ∀ b : Symbol, pk 6 (rowv (((q, a), mvm m.val) :: tb) none b) 7 =
      pk 6 (rowv tb none b) 7 + plc m.val * (if b = a then 2^q.val else 0) := by
    intro b
    have h := child_word hole b m
    rw [hwm, show (8 : ℕ) = 7 + 1 from rfl, pk_split, pk_congr fun c hc => rowv_mark _ (some (q, a)) b c hc] at h
    have e7 : pk 6 (fun i => rowv (((q, a), mvm m.val) :: tb) (some (q, a)) b (7 + i)) 1 = if b = a then 2^q.val else 0 := by
      simp only [pk, Nat.add_zero, Nat.mul_zero]
      exact rowv_mark7 _ _ _ _
    rw [e7, big, Nat.mul_one, Nat.mul_add, show 6 * 7 = 42 from rfl, Nat.mul_comm (2^42)] at h
    rw [Nat.mul_comm (plc m.val)]
    have h' : pk 6 (rowv tb none b) 7 + ((if b = a then 2^q.val else 0) * plc m.val + (if b = a then 2^q.val else 0) * 2^42) =
      pk 6 (rowv (((q, a), mvm m.val) :: tb) none b) 7 + (if b = a then 2^q.val else 0) * 2^42 := h
    omega
  unfold enc
  rw [key 0, key 1]
  ring

end BB5.Engine


/-! Soundness of the batch check. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Facts that the check gives for one parent table. -/
structure Parent (S T c : ℕ) (last : Bool) (Ds : List ℕ) (tb : Program 5) (q : Fin 5) (a : Symbol) : Prop where
  hS : 63 ≤ S
  hS' : S ≤ 0x2000
  hT : T < S
  hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T
  hole : tb.get (q, a) = none
  card : (holes tb).card ≤ c + 1
  hlast : last = true → c ≤ 1

theorem child_card {tb : Program 5} {k : Key 5} {m : Move 5} {c : ℕ} (hole : tb.get k = none)
    (card : (holes tb).card ≤ c + 1) : (holes ((k, m) :: tb)).card ≤ c := by
  rw [holes_add, Finset.card_erase_of_mem (by simp [holes, hole])]
  omega

theorem stuck_lane {S T : ℕ} {tb : Program 5} {h : Option (Key 5)} (hT : T < S) (hT' : S ≤ 0x2000)
    (cap : (holes tb).card ≤ 1)
    (k : ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[T] init1).K = 0) : TB tb := by
  have r := run_rel (S := S) tb h T hT.le
  cases e : nrun tb T nstart with
  | none => exact stuck_sound cap (by omega) e
  | some d =>
    rw [e] at r
    have := r.1
    rw [k] at this
    have := Nat.two_pow_pos d.q.val
    omega

theorem alive_lane {S T : ℕ} {tb : Program 5} {h : Option (Key 5)} {Ds : List ℕ} (hS : 63 ≤ S) (hS' : S ≤ 0x2000)
    (hT : T < S) (hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T)
    (k : ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[T] init1).K ≠ 0)
    (l : loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[T-D] init1)
      ((lstep S (hwm tb h 0) (hwm tb h 0 ^^^ hwm tb h 1))^[T] init1) Ds ≠ 0) : TB tb := by
  obtain ⟨D, hm, ok⟩ := loops_mem l
  obtain ⟨d1, d2⟩ := hD D hm
  have rz := run_rel (S := S) tb h T hT.le
  have rs := run_rel (S := S) tb h (T-D) (by omega)
  have bz := run_bd (S := S) (t0 := hwm tb h 0) (tx := hwm tb h 0 ^^^ hwm tb h 1) T hT.le
  have bs := run_bd (S := S) (t0 := hwm tb h 0) (tx := hwm tb h 0 ^^^ hwm tb h 1) (T-D) (by omega)
  obtain ⟨n1, n2⟩ := loopN_lt (D := D) hS hT (by omega : T - D < S) bz bs
  have split := nrun_add tb (T-D) D nstart
  rw [show T - D + D = T by omega] at split
  cases es : nrun tb (T-D) nstart with
  | none =>
    rw [es, Option.bind_none] at split
    rw [split] at rz
    exact absurd rz k
  | some cs =>
    rw [es, Option.bind_some] at split
    cases ez : nrun tb T nstart with
    | none => rw [ez] at rz; exact absurd rz k
    | some cz =>
      rw [ez] at rz split
      rw [es] at rs
      exact loop_lane tb d1 (by omega) (by omega : T = (T-D) + D) bz rz rs es split.symm n1 n2 ok

theorem beq_eq {a b : ℕ} (h : Nat.beq a b = true) : a = b := Nat.eq_of_beq_eq_true h

/-- Successors that go to one of two unused states are interchangeable. -/
theorem sym_step {tb : Program 5} {q : Fin 5} {a : Symbol} {w s : ℕ} {m m' : Move 5} (e : Fin 5 ≃ Fin 5)
    (h0 : e 0 = 0) (moved : ∀ x : Fin 5, e x ≠ x → x.val = s ∨ x.val = s+1)
    (code : enc tb = w % 2^84) (key : w.testBit (84 + (q.val + 5 * a.val)) = true)
    (free : Nat.land w (Nat.mul 1 (useMask s)) = 0)
    (use : ∀ q t : Fin 5, ∀ a : Symbol, (q.val = s ∨ q.val = s+1 ∨ t.val = s ∨ t.val = s+1) →
      Nat.testBit (useMask s) (42 * a.val + (6 * (2 + t.val) + q.val)) = true)
    (useh : ∀ q : Fin 5, ∀ a : Symbol, (q.val = s ∨ q.val = s+1) → Nat.testBit (useMask s) (84 + (q.val + 5 * a.val)) = true)
    (hm : symMove e m = m') (good : TB (((q, a), m') :: tb)) : TB (((q, a), m) :: tb) := by
  have free' : Nat.land w (useMask s) = 0 := by rwa [show Nat.mul 1 (useMask s) = useMask s from Nat.one_mul _] at free
  refine sym_sound e h0 ?_ ?_ (hm ▸ good)
  · by_contra hq
    exact land_bit free' key (useh q a (moved q hq))
  · intro r b v hv
    have hb := b.isLt
    have hr := r.isLt
    have hs := v.state.isLt
    have bit := mod_bit code (by omega) (enc_bit hv)
    constructor
    · by_contra hq
      exact land_bit free' bit (use r v.state b ((moved r hq).elim Or.inl fun x => Or.inr (Or.inl x)))
    · by_contra hq
      exact land_bit free' bit (use r v.state b (Or.inr (Or.inr (moved _ hq))))

theorem chk_sound {S T N c : ℕ} {last : Bool} {Ds : List ℕ} {ar Y3 Y2 : ℕ} {ps : List Pass}
    (ok : chk S T N last Ds ar Y3 Y2 ps = true) (hlast : last = true → c ≤ 1)
    (sub : ∀ q ∈ ps, ∀ j, q.2.1 ≤ j → j < q.2.1 + total q.1 → Good c (lane 96 q.2.2 j)) :
    ∀ i, i < N → Good (c+1) (lane 96 ar i) := by
  unfold chk at ok
  simp only [Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g6⟩, g7⟩, g8⟩, g9⟩, g10⟩, g11⟩ := ok
  have hS : 63 ≤ S := Nat.le_of_ble_eq_true g1
  have hS' : S ≤ 0x2000 := Nat.le_of_ble_eq_true g2
  have hT : T < S := by rwa [Nat.blt_eq] at g3
  have hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T := by
    intro D h
    have := List.all_eq_true.mp g4 D h
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp this
    exact ⟨Nat.le_of_ble_eq_true x, Nat.le_of_ble_eq_true y⟩
  have pos : 0 < S := by omega
  have posW : 0 < S * 20 := by omega
  have p48' := p48 hS
  have oneS : 1 < 2^S := Nat.one_lt_two_pow (by omega)
  have oneW : 1 < 2^(S*20) := Nat.one_lt_two_pow (by omega)
  have big : 2^200 ≤ 2^(S*20) := Nat.pow_le_pow_right (by decide) (by omega)
  -- the parents
  let w : ℕ → ℕ := lane 96 ar
  have hw : ∀ i, w i < 2^(S*20) := fun i =>
    lt_of_lt_of_le (lane_lt 96 ar i) (Nat.pow_le_pow_right (by decide) (by omega))
  have hA : vec (Nat.mul S 20) (lane 96 ar) N = pk (S*20) w N := vec_eq _ _ _
  rw [hA] at g6 g7 g8 g9 g11
  have eo : ones S (Nat.mul 20 N) = pk S (fun _ => 1) (20*N) := ones_eq pos _
  have ep : ones (Nat.mul S 20) N = pk (S*20) (fun _ => 1) N := ones_eq posW _
  have er : ones S 20 = pk S (fun _ => 1) 20 := ones_eq pos _
  have em : ∀ c, Nat.mul (pk S (fun _ => 1) (20*N)) c = pk S (fun _ => c) (20*N) := fun c => by
    rw [show Nat.mul (pk S (fun _ => 1) (20*N)) c = pk S (fun _ => 1) (20*N) * c from rfl, pk_mul]; simp
  have field : ∀ c m, c ≤ 89 → m < 2^42 + 1 →
      pA (pk (S*20) (fun _ => 1) N) (pk (S*20) w N) c m = pk (S*20) (fun i => (w i >>> c) &&& m) N := by
    intro c m hc hm
    refine pA_pk w hw (by omega) (lt_of_lt_of_le (lt_of_lt_of_le hm ?_) (Nat.pow_le_pow_right (by decide) (by omega : 43 ≤ S*20 - c)))
    decide
  rw [eo, ep] at g7 g11
  rw [ep] at g6 g8 g9
  rw [er] at g7 g11
  rw [field 0 _ (by decide) (by decide), field 42 _ (by decide) (by decide), field 84 _ (by decide) (by decide),
    field 89 _ (by decide) (by decide)] at g6 g7 g11
  rw [tabs_pk, tabs_pk] at g7 g11
  set τ0 := tau w 0 84 with hτ0
  set τ1 := tau w 42 89 with hτ1
  have b0 : ∀ i, τ0 i < 2^48 := tau_lt w 0 84
  have b1 : ∀ i, τ1 i < 2^48 := tau_lt w 42 89
  have bx : ∀ i, τ0 i ^^^ τ1 i < 2^48 := fun i => Nat.xor_lt_two_pow (b0 i) (b1 i)
  have ex : Nat.xor (pk S τ0 (20*N)) (pk S τ1 (20*N)) = pk S (fun i => τ0 i ^^^ τ1 i) (20*N) :=
    pk_xor pos (fun i => (b0 i).trans p48') (fun i => (b1 i).trans p48') _
  have ei : (⟨pk S (fun _ => 1) (20*N), 0, 0, 0, 0, 0⟩ : St) = pkS S (20*N) fun _ => init1 := by
    simp only [pkS, init1, pk_zero]
  have efull : Nat.sub (Nat.shiftLeft 1 S) 1 = 2^S - 1 := congrArg (· - 1) (Nat.one_shiftLeft S)
  have efull1 : Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1 = 2^(S-1) - 1 := congrArg (· - 1) (Nat.one_shiftLeft (S-1))
  rw [ex, em, em, em, efull, ei] at g7 g11
  set F := step (2^S-1) (pk S τ0 (20*N)) (pk S (fun i => τ0 i ^^^ τ1 i) (20*N)) (pk S (fun _ => 1) (20*N))
    (pk S (fun _ => 0x7df7df7df7df) (20*N)) (pk S (fun _ => 0x1041041) (20*N)) (pk S (fun _ => 31) (20*N)) with hF
  set g := get (hist F T (pkS S (20*N) fun _ => init1) []) with hgdef
  have hg : ∀ D ≤ T, g D = pkS S (20*N) fun i => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T-D] init1 := by
    intro D h
    rw [hgdef, get_hist F T D h, hF, iter_pk hS b0 bx _ (by omega)]
  obtain ⟨l1, l2⟩ := loops_pk hS hT hS' τ0 (fun i => τ0 i ^^^ τ1 i) Ds hD hg
  rw [efull1, show Nat.sub S 1 = S - 1 from rfl, l1] at g11
  set z : ℕ → St := fun i => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T] init1 with hz
  have bz : ∀ i, Bd T (z i) := fun i => run_bd T hT.le
  rw [hg 0 (Nat.zero_le _)] at g7 g11
  simp only [Nat.sub_zero] at g7 g11
  -- fix a parent
  intro i hi tb code card
  change enc tb = w i % 2^84 at code
  have lowb0 : (w i >>> 0) &&& 0x3ffffffffff = pk 6 (rowv tb none 0) 7 := by
    rw [← (enc_low tb).1, code, Nat.shiftRight_zero, show 0x3ffffffffff = 2^42 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have lowb1 : (w i >>> 42) &&& 0x3ffffffffff = pk 6 (rowv tb none 1) 7 := by
    rw [← (enc_low tb).2, code, Nat.shiftRight_eq_div_pow, show 0x3ffffffffff = 2^42 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  simp only [wf, Bool.and_eq_true] at g6
  obtain ⟨⟨⟨w1, w2⟩, w3⟩, w4⟩ := g6
  have w1 := beq_eq w1
  have w2 := beq_eq w2
  have w3 := beq_eq w3
  have w4 := beq_eq w4
  rw [field 84 _ (by decide) (by decide)] at w1 w2
  have b10 : ∀ i, (w i >>> 84) &&& 1023 ≤ 1023 := fun i => Nat.and_le_right
  have one1 : ((((w i >>> 84) &&& 1023) + 1023) >>> 10) &&& 1 = 1 := by
    have e : (pk (S*20) (fun i => ((w i >>> 84) &&& 1023) + 1 * 1023) N >>> 10) &&& pk (S*20) (fun _ => 1) N =
        pk (S*20) (fun _ => 1) N := by
      rw [← pk_add, ← pk_mul]; exact w1
    rw [pk_shr_land (by omega) (fun j => by have := b10 j; omega) (fun _ => Nat.one_lt_two_pow (by omega))] at e
    simpa using pk_inj (fun j => lt_of_le_of_lt Nat.and_le_right oneW) (fun _ => oneW) e i hi
  have pos1 : ∀ j, j < N → 1 ≤ (w j >>> 84) &&& 1023 := by
    intro j hj
    have e : (pk (S*20) (fun i => ((w i >>> 84) &&& 1023) + 1 * 1023) N >>> 10) &&& pk (S*20) (fun _ => 1) N =
        pk (S*20) (fun _ => 1) N := by
      rw [← pk_add, ← pk_mul]; exact w1
    rw [pk_shr_land (by omega) (fun j => by have := b10 j; omega) (fun _ => Nat.one_lt_two_pow (by omega))] at e
    have := pk_inj (fun j => lt_of_le_of_lt Nat.and_le_right oneW) (fun _ => oneW) e j hj
    by_contra h0
    have h0 : (w j >>> 84) &&& 1023 = 0 := by omega
    simp only [h0] at this
    exact absurd this (by decide)
  have one2 : (((w i >>> 84) &&& 1023) - 1) &&& ((w i >>> 84) &&& 1023) = 0 := by
    have e : (pk (S*20) (fun i => (w i >>> 84) &&& 1023) N - pk (S*20) (fun _ => 1) N) &&&
        pk (S*20) (fun i => (w i >>> 84) &&& 1023) N = 0 := w2
    rw [pk_sub _ _ _ pos1, pk_land posW (fun j => by have := b10 j; omega) (fun j => by have := b10 j; omega)] at e
    exact pk_eq_zero e i hi
  obtain ⟨q, a, key⟩ := onehot ⟨_, Nat.lt_succ_of_le (b10 i)⟩ one1 one2
  simp only at key
  have keybit : (w i).testBit (84 + (q.val + 5 * a.val)) = true := by
    have h := congrArg (fun x => Nat.testBit x (q.val + 5 * a.val)) key
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_eq_true, Nat.testBit_shiftRight] at h
    exact h.1
  have h0 : (w i >>> 84) &&& 31 = if (0 : Symbol) = a then 2^q.val else 0 := by
    have e : (w i >>> 84) &&& 31 = ((w i >>> 84) &&& 1023) % 32 := by
      rw [show 31 = 2^5 - 1 from rfl, show 1023 = 2^10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [e, key]
    have : ∀ q : Fin 5, ∀ a : Symbol, 2^(q.val + 5*a.val) % 32 = if (0 : Symbol) = a then 2^q.val else 0 := by decide
    exact this q a
  have h1 : (w i >>> 89) &&& 31 = if (1 : Symbol) = a then 2^q.val else 0 := by
    have e : (w i >>> 89) &&& 31 = ((w i >>> 84) &&& 1023) / 32 := by
      rw [show 31 = 2^5 - 1 from rfl, show 1023 = 2^10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
        Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      omega
    rw [e, key]
    have : ∀ q : Fin 5, ∀ a : Symbol, 2^(q.val + 5*a.val) / 32 = if (1 : Symbol) = a then 2^q.val else 0 := by decide
    exact this q a
  have hole : tb.get (q, a) = none := by
    cases e : tb.get (q, a) with
    | none => rfl
    | some m =>
      exfalso
      have hs := m.state.isLt
      have hq := q.isLt
      have b := enc_bit e
      have mul : ∀ f : ℕ → ℕ, Nat.mul (pk (S*20) f N) 0x1041041041 = pk (S*20) (fun j => f j * 0x1041041041) N := fun f => pk_mul _ _ _
      have r31 : ∀ (j k : ℕ), (w j >>> k) &&& 31 ≤ 31 := fun j k => Nat.and_le_right
      have r42 : ∀ (j k : ℕ), (w j >>> k) &&& 0x3ffffffffff ≤ 0x3ffffffffff := fun j k => Nat.and_le_right
      rcases (by omega : a.val = 0 ∨ a.val = 1) with ha | ha
      · have ha' : a = 0 := Fin.ext ha
        subst ha'
        rw [mul] at w3
        have w3' := (pk_land posW (fun j => by have := r42 j 0; omega) (fun j => by have := r31 j 84; omega) N).symm.trans w3
        have z := pk_eq_zero w3' i hi
        simp only [h0, if_true, lowb0, ← (enc_low tb).1] at z
        refine land_bit z (j := 6 * (2 + m.state.val) + q.val) ?_ (rep7_bit q m.state)
        rw [Nat.testBit_mod_two_pow]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, by simpa using b⟩
      · have ha' : a = 1 := Fin.ext ha
        subst ha'
        rw [mul] at w4
        have w4' := (pk_land posW (fun j => by have := r42 j 42; omega) (fun j => by have := r31 j 89; omega) N).symm.trans w4
        have z := pk_eq_zero w4' i hi
        simp only [h1, if_true, lowb1, ← (enc_low tb).2] at z
        refine land_bit z (j := 6 * (2 + m.state.val) + q.val) ?_ (rep7_bit q m.state)
        rw [Nat.testBit_div_two_pow]
        rw [Nat.add_comm]
        simpa using b
  have idx : ∀ m, m < 20 → 20*i + m < 20*N ∧ (20*i + m)/20 = i ∧ (20*i+m)%20 = m := fun m hm => by omega
  have t0 : ∀ m : Fin 20, τ0 (20*i + m.val) = hwm (((q, a), mvm m.val) :: tb) (some (q, a)) 0 := by
    intro m
    obtain ⟨_, i1, i2⟩ := idx m.val m.isLt
    rw [hτ0, tau, i1, i2, lowb0, h0]
    exact child_word hole 0 m
  have t1 : ∀ m : Fin 20, τ1 (20*i + m.val) = hwm (((q, a), mvm m.val) :: tb) (some (q, a)) 1 := by
    intro m
    obtain ⟨_, i1, i2⟩ := idx m.val m.isLt
    rw [hτ1, tau, i1, i2, lowb1, h1]
    exact child_word hole 1 m
  -- the open entry is reached
  have marked : (z (20*i)).M.testBit 47 = true := by
    have e := congrArg (fun x => Nat.testBit x (S*20*i)) (beq_eq g7)
    have o1 : (pk (S*20) (fun _ => 1) N).testBit (S*20*i) = true := by
      rw [lane_bit posW (fun _ => oneW)]; simp [hi]
    simp only [show ∀ x y : ℕ, Nat.land x y = x &&& y from fun _ _ => rfl, Nat.testBit_and, o1, Bool.and_true,
      show ∀ x y : ℕ, Nat.shiftRight x y = x >>> y from fun _ _ => rfl, Nat.testBit_shiftRight, pkS] at e
    rw [testBit_pk pos (fun j => (bz j).M.trans p48')] at e
    have e1 : (47 + S*20*i) / S = 20*i := by
      rw [show 47 + S*20*i = 47 + S*(20*i) by ring, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt (by omega), Nat.zero_add]
    have e2 : (47 + S*20*i) % S = 47 := by
      rw [show 47 + S*20*i = 47 + S*(20*i) by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [e1, e2] at e
    simpa using (Bool.and_eq_true_iff.mp e).2
  have first : firstMissing tb 47176865 (start 5) = some (q, a) := by
    have m0 := marked
    rw [show 20*i = 20*i + (0 : Fin 20).val by simp, hz] at m0
    simp only [t0, t1] at m0
    obtain ⟨j, d, hj, run, at_h⟩ := run_mark (S := S) _ _ T hT.le m0
    have := missing_of_visit hole j _ d run (Option.some.inj at_h).symm
    rw [posOf_start] at this
    exact firstMissing_mono (by omega) _ this
  have ccard : ∀ m : Move 5, (holes (((q, a), m) :: tb)).card ≤ c := fun m => child_card hole card
  -- the exchange of unused states
  have symW : ∀ (Y s : ℕ), symOK (pk (S*20) (fun _ => 1) N) (pk (S*20) w N) Y (useMask s) = true → useMask s < 2^100 →
      ∃ y : ℕ → ℕ, Y = pk (S*20) y N ∧ (∀ j, y j < 2^(S*20)) ∧ (∀ j, j < N → y j ≤ 1) ∧ Nat.land (w i) (y i * useMask s) = 0 := by
    intro Y s h hu
    simp only [symOK, Bool.and_eq_true] at h
    obtain ⟨s1, s2⟩ := h
    have s1 := beq_eq s1
    have s2 := beq_eq s2
    have bY : Y < 2^(S*20*N) := by
      rw [← s1]
      exact lt_of_le_of_lt Nat.and_le_right (pk_lt (fun _ => oneW) N)
    have eY := pk_lane (S := S*20) Y N bY
    have small : ∀ j, j < N → lane (S*20) Y j ≤ 1 := by
      intro j hj
      have e : pk (S*20) (fun j => lane (S*20) Y j &&& 1) N = pk (S*20) (lane (S*20) Y) N := by
        rw [← pk_land posW (lane_lt _ _) (fun _ => oneW), eY]; exact s1
      have := pk_inj (fun j => lt_of_le_of_lt Nat.and_le_right oneW) (lane_lt _ _) e j hj
      rw [← this]
      exact Nat.and_le_right
    refine ⟨fun j => if j < N then lane (S*20) Y j else 0, ?_, ?_, ?_, ?_⟩
    · conv_lhs => rw [← eY]
      exact pk_congr fun j hj => by simp [hj]
    · intro j; simp only; split
      · exact lane_lt _ _ _
      · exact Nat.two_pow_pos _
    · intro j hj; simp only [hj, if_true]; exact small j hj
    · simp only [hi, if_true]
      have eY' : Y = pk (S*20) (fun j => if j < N then lane (S*20) Y j else 0) N := by
        conv_lhs => rw [← eY]
        exact pk_congr fun j hj => by simp [hj]
      have s2' : pk (S*20) w N &&& pk (S*20) (fun j => (if j < N then lane (S*20) Y j else 0) * useMask s) N = 0 := by
        rw [← pk_mul, ← eY']; exact s2
      rw [pk_land posW hw (fun j => ?_)] at s2'
      · have := pk_eq_zero s2' i hi
        simpa [hi] using this
      · have : (if j < N then lane (S*20) Y j else 0) ≤ 1 := by
          split
          · exact small j ‹_›
          · omega
        have := Nat.mul_le_mul_right (useMask s) this
        omega
  obtain ⟨y3, eY3, by3, small3, free3⟩ := symW Y3 3 g8 (by decide +kernel)
  obtain ⟨y2, eY2, by2, small2, free2⟩ := symW Y2 2 g9 (by decide +kernel)
  -- every successor is covered
  have cover : ∀ m : Fin 20,
      ((z (20*i+m.val)).K ≠ 0 ∧ loops (S-1) (2^(S-1)-1) 1
          (fun D => (lstep S (τ0 (20*i+m.val)) (τ0 (20*i+m.val) ^^^ τ1 (20*i+m.val)))^[T-D] init1) (z (20*i+m.val)) Ds ≠ 0) ∨
      (last = true ∧ (z (20*i+m.val)).K = 0) ∨ (y3 i = 1 ∧ 16 ≤ m.val) ∨ (y2 i = 1 ∧ 12 ≤ m.val ∧ m.val < 16) ∨
      (∃ q ∈ ps, ∃ j, q.2.1 ≤ j ∧ j < q.2.1 + total q.1 ∧ wcode ar i + plc m.val * wmul ar i = wcode q.2.2 j) := by
    intro m
    obtain ⟨i0, i1, i2⟩ := idx m.val m.isLt
    have e := congrArg (fun x => Nat.testBit x (S*(20*i+m.val))) (beq_eq g11)
    have two : 2 ≤ 2^S := by omega
    have o1 : (pk S (fun _ => 1) (20*N)).testBit (S*(20*i+m.val)) = true := by
      rw [lane_bit pos (fun _ => oneS)]; simp [i0]
    let al : ℕ → ℕ := fun j => (((z j).K + 31) >>> 5) &&& 1
    have eal : bitAt (pk S (fun _ => 1) (20*N)) (Nat.add (pkS S (20*N) z).K (pk S (fun _ => 31) (20*N))) 5 = pk S al (20*N) := by
      change ((pk S (fun j => (z j).K) (20*N) + pk S (fun _ => 31) (20*N)) >>> 5) &&& _ = _
      rw [pk_add, pk_shr_land (by omega) (fun j => by have := (bz j).K; omega) (fun _ => Nat.one_lt_two_pow (by omega))]
    have bal : ∀ j, al j ≤ 1 := fun j => Nat.and_le_right
    have alive : ∀ j, (al j).testBit 0 = true → (z j).K ≠ 0 := by
      intro j h k
      simp only [al, k] at h
      exact absurd h (by decide)
    have dead : ∀ j, (Nat.sub 1 (al j)).testBit 0 = true → (z j).K = 0 := by
      intro j h
      by_contra k
      have : al j = 1 := by
        have := (bz j).K
        change (((z j).K + 31) >>> 5) &&& 1 = 1
        rw [Nat.shiftRight_eq_div_pow, show ((z j).K + 31) / 2^5 = 1 by omega]
        rfl
      rw [this] at h
      exact absurd h (by decide)
    have blp : ∀ x, (Nat.land (pk S al (20*N)) (pk S (fun i => loops (S-1) (2^(S-1)-1) 1
        (fun D => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T-D] init1) ((lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T] init1) Ds) (20*N))).testBit (S*x) = true →
        (z x).K ≠ 0 ∧ loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (τ0 x) (τ0 x ^^^ τ1 x))^[T-D] init1) (z x) Ds ≠ 0 := by
      intro x h
      rw [show ∀ x y : ℕ, Nat.land x y = x &&& y from fun _ _ => rfl, Nat.testBit_and, lane_bit pos (fun j => by have := bal j; omega),
        lane_bit pos (fun j => by have := l2 j; omega)] at h
      simp only [Bool.and_eq_true] at h
      refine ⟨alive x h.1.2, fun k => ?_⟩
      have := h.2.2
      rw [show loops (S-1) (2^(S-1)-1) 1 (fun D => (lstep S (τ0 x) (τ0 x ^^^ τ1 x))^[T-D] init1)
        ((lstep S (τ0 x) (τ0 x ^^^ τ1 x))^[T] init1) Ds = 0 from k] at this
      simp at this
    have bdead : (Nat.sub (pk S (fun _ => 1) (20*N)) (pk S al (20*N))).testBit (S*(20*i+m.val)) = true → (z (20*i+m.val)).K = 0 := by
      intro h
      rw [show Nat.sub (pk S (fun _ => 1) (20*N)) (pk S al (20*N)) = pk S (fun j => 1 - al j) (20*N) from pk_sub _ _ _ (fun j _ => bal j),
        lane_bit pos (fun j => by omega)] at h
      exact dead _ (Bool.and_eq_true_iff.mp h).2
    have bsym : ∀ (Y : ℕ) (y : ℕ → ℕ) (k : ℕ), Y = pk (S*20) y N → y i ≤ 1 →
        (∀ j, y j < 2^(S*20)) → (∀ j, j < N → y j ≤ 1) →
        (Nat.mul Y (vec S (ind k) 20)).testBit (S*(20*i+m.val)) = true → y i = 1 ∧ k ≤ m.val ∧ m.val < k+4 := by
      intro Y y k hY hy _ hall h
      have hi1 : ∀ x, ind k x ≤ 1 := fun x => by unfold ind; cases (Nat.ble k x && Nat.blt x (Nat.add k 4)) <;> decide
      have e1 : Nat.mul Y (vec S (ind k) 20) = pk S (fun x => (if x < 20*N then y (x/20) * ind k (x%20) else 0)) (20*N) := by
        rw [hY, vec_eq]
        change pk (S*20) y N * pk S (ind k) 20 = _
        rw [pk_spread _ _ _ _ (by decide)]
        exact pk_congr fun x hx => by simp [hx]
      rw [e1, lane_bit pos (fun x => ?_)] at h
      · simp only [i0, if_true, i1, i2, decide_true, Bool.true_and] at h
        have hh := hi1 m.val
        have : y i = 1 ∧ ind k m.val = 1 := by
          rcases (by omega : y i = 0 ∨ y i = 1) with a | a <;> rcases (by omega : ind k m.val = 0 ∨ ind k m.val = 1) with b | b <;>
            simp [a, b] at h ⊢
        refine ⟨this.1, ?_⟩
        have hk := this.2
        unfold ind at hk
        cases hb : (Nat.ble k m.val && Nat.blt m.val (Nat.add k 4)) with
        | false => rw [hb] at hk; exact absurd hk (by decide)
        | true =>
          obtain ⟨u, v⟩ := Bool.and_eq_true_iff.mp hb
          rw [Nat.blt_eq] at v
          exact ⟨Nat.le_of_ble_eq_true u, v⟩
      · split
        · rename_i hx
          have := Nat.mul_le_mul (hall (x/20) (by omega)) (hi1 (x%20))
          omega
        · omega
    simp only [show ∀ x y : ℕ, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or, o1, Bool.or_eq_true] at e
    rw [eal] at e
    rcases e with (e | e | e) | e
    · cases last with
      | false => exact Or.inl (blp _ e)
      | true =>
        simp only [cond_true, show ∀ x y : ℕ, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or, Bool.or_eq_true] at e
        rcases e with e | e
        · exact Or.inl (blp _ e)
        · exact Or.inr (Or.inl ⟨rfl, bdead e⟩)
    · obtain ⟨u, v, _⟩ := bsym Y3 y3 16 eY3 (small3 i hi) by3 small3 e
      exact Or.inr (Or.inr (Or.inl ⟨u, v⟩))
    · obtain ⟨u, v, v'⟩ := bsym Y2 y2 12 eY2 (small2 i hi) by2 small2 e
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, v, v'⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (pass_mem pos g10 m.isLt e))))
  have children : ∀ k, (hk : k < 20) → TB (((q, a), mvm k) :: tb) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      obtain ⟨i0, i1, i2⟩ := idx k hk
      have c0 := t0 ⟨k, hk⟩
      have c1 := t1 ⟨k, hk⟩
      simp only at c0 c1
      rcases cover ⟨k, hk⟩ with ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2, e3⟩ | ⟨p, hp, j, j1, j2, hj⟩
      · simp only [hz, c0, c1] at e1 e2
        exact alive_lane hS hS' hT hD e1 e2
      · simp only [hz, c0, c1] at e2
        exact stuck_lane hT hS' (le_trans (ccard _) (hlast e1)) e2
      · rw [e1] at free3
        refine sym_step (s := 3) (Equiv.swap 3 4) (by decide) (by decide) code keybit free3 ?_ ?_ (swap3 ⟨k, hk⟩ e2)
          (ih (k-4) (by simp only at e2; omega) (by omega))
        · intro q s a h
          exact use3 q s a (by rcases h with h | h | h | h <;> simp [Fin.ext_iff, h])
        · intro q a h
          exact use3h q a (by rcases h with h | h <;> simp [Fin.ext_iff, h])
      · rw [e1] at free2
        refine sym_step (s := 2) (Equiv.swap 2 3) (by decide) (by decide) code keybit free2 ?_ ?_ (swap2 ⟨k, hk⟩ e2 e3)
          (ih (k-4) (by simp only at e2; omega) (by omega))
        · intro q s a h
          exact use2 q s a (by rcases h with h | h | h | h <;> simp [Fin.ext_iff, h])
        · intro q a h
          exact use2h q a (by rcases h with h | h <;> simp [Fin.ext_iff, h])
      · refine sub p hp j j1 j2 _ ?_ (ccard _)
        have cc := child_code hole ⟨k, hk⟩
        simp only at cc hj
        have e1 : wcode ar i = enc tb := by
          rw [code]
          exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))).symm
        have e2 : wmul ar i = (if (0 : Symbol) = a then 2^q.val else 0) + 0x40000000000 * (if (1 : Symbol) = a then 2^q.val else 0) := by
          have ek : wkey ar i = (w i >>> 84) &&& 1023 := by
            change (ar >>> (96*i + 84)) % 1024 = (((ar >>> (96*i)) % 2^96) >>> 84) &&& 1023
            rw [show 1023 = 2^10 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_add,
              Nat.shiftRight_eq_div_pow _ 84, Nat.shiftRight_eq_div_pow _ 84]
            omega
          change (wkey ar i) % 32 + 0x40000000000 * ((wkey ar i) / 32) = _
          rw [ek, key]
          have : ∀ q : Fin 5, ∀ a : Symbol, 2^(q.val + 5*a.val) % 32 + 0x40000000000 * (2^(q.val + 5*a.val) / 32) =
            (if (0 : Symbol) = a then 2^q.val else 0) + 0x40000000000 * (if (1 : Symbol) = a then 2^q.val else 0) := by decide
          exact this q a
        rw [cc, ← e1, ← e2, hj]
        exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))).symm
  exact branchR first fun m => by
    obtain ⟨k, hk, rfl⟩ := all_mvm m
    exact children k hk

end BB5.Engine


/-! Groups of batches, checked in one declaration, and the program that computes their data. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- An array of `n` table codes with 96 bits per table; each table has at most `c` open entries. -/
structure Arr where
  c : ℕ
  n : ℕ
  a : ℕ

def Arr.ok (x : Arr) : Prop := ∀ i, i < x.n → Good x.c (lane 96 x.a i)

theorem Good.mono {c d w : ℕ} (h : c ≤ d) (g : Good d w) : Good c w := fun tb e k => g tb e (k.trans h)

/-- One batch: parents, masks for unused states, and where the undecided successors went. -/
structure Rec where
  T : ℕ
  arr : Arr
  y3 : ℕ
  y2 : ℕ
  ps : List Pass

def nth : List Arr → ℕ → Arr
  | [], _ => ⟨0, 0, 0⟩
  | x :: _, 0 => x
  | _ :: xs, n+1 => nth xs n

/-- Targets of the passed lanes fit: enough open entries allowed, long enough. The third component
of a pass is here the index of the target array. -/
def fits (c : ℕ) (env : List Arr) : List Pass → Bool
  | [] => true
  | p :: ps => Nat.ble c (nth env p.2.2).c && Nat.ble (Nat.add p.2.1 (total p.1)) (nth env p.2.2).n && fits c env ps

end BB5.Engine


/-! Data for the grouped check, computed while the file is read. Nothing here needs a proof: the kernel checks the data. -/

namespace BB5.Engine
open BB5.Lane

/-- Plain data of one batch: steps, open entries, number of parents, parents, masks, passed lanes. -/
abbrev RD := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List Pass
abbrev AD := ℕ × ℕ × ℕ
def AD.arr : AD → Arr | (c, n, a) => ⟨c, n, a⟩
/-- Follow a coded table; the key of the first missing entry, or none after `lim` steps. -/
def scan (code lim : ℕ) : Option ℕ := Id.run do
  let t0 := code % 0x40000000000
  let t1 := code >>> 42
  let mut q := 0
  let mut a := 0
  let mut l := 0
  let mut r := 0
  for _ in [0:lim] do
    let e := (if a = 0 then t0 else t1) >>> q
    let s := if e.testBit 12 then 0 else if e.testBit 18 then 1 else if e.testBit 24 then 2 else
      if e.testBit 30 then 3 else if e.testBit 36 then 4 else 5
    if s = 5 then return some (q + 5*a)
    let w := e % 2
    if e.testBit 6 then
      a := l % 2
      l := l / 2
      r := 2 * r + w
    else
      a := r % 2
      r := r / 2
      l := 2 * l + w
    q := s
  return none

def packW (W : ℕ) (ws : Array ℕ) : ℕ := ws.foldr (fun w acc => (acc <<< W) ||| w) 0

structure Out where
  a : ℕ
  y3 : ℕ
  y2 : ℕ
  /-- stuck successors: lane and code with its open key -/
  ints : Array (ℕ × ℕ)
  /-- undecided successors: lane and code -/
  hard : Array (ℕ × ℕ)
  deriving Inhabited

/-- Simulate a few parents and list the successors that are not decided. Small numbers are much faster here. -/
def runSub (S T : ℕ) (last : Bool) (Ds : List ℕ) (ws : Array ℕ) (off : ℕ) : Array (ℕ × ℕ) × Array (ℕ × ℕ) := Id.run do
  let W := S * 20
  let N := ws.size
  let A := packW W ws
  let y3 := packW W (ws.map fun w => if w &&& useMask 3 = 0 then 1 else 0)
  let y2 := packW W (ws.map fun w => if w &&& useMask 2 = 0 then 1 else 0)
  let o := ones S (20 * N)
  let p := ones W N
  let r := ones S 20
  let mv := vec S mvf 20
  let T0 := tabs r mv (pA p A 0 0x3ffffffffff) (pA p A 84 31)
  let T1 := tabs r mv (pA p A 42 0x3ffffffffff) (pA p A 89 31)
  let H := hist (step (2^S-1) T0 (T0 ^^^ T1) o (o * 0x7df7df7df7df) (o * 0x1041041) (o * 31)) T ⟨o, 0, 0, 0, 0, 0⟩ []
  let z := get H 0
  let al := bitAt o (z.K + o * 31) 5
  let lp := al &&& loops (S-1) (2^(S-1)-1) o (get H) z Ds
  let ok := (if last then lp ||| (o - al) else lp) ||| (y3 * vec S (ind 16) 20 ||| y2 * vec S (ind 12) 20)
  let und := o ^^^ ok
  let mut ints := #[]
  let mut hard := #[]
  for i in [0:N] do
    let U := (und >>> (W*i)) % 2^W
    if U ≠ 0 then
      let live := (al >>> (W*i)) % 2^W
      let w := ws[i]!
      let key := Nat.log2 (w >>> 84)
      let sh := if key < 5 then key else key - 5 + 42
      for m in [0:20] do
        if (U >>> (S*m)) % 2 = 1 then
          let code := w % 2^84 + ((mvf m - 2^42) <<< sh)
          let x := 20*(off+i)+m
          if (live >>> (S*m)) % 2 = 1 then hard := hard.push (x, code)
          else match scan code (T+1) with
            | some k => ints := ints.push (x, code + 2^(84+k))
            | none => hard := hard.push (x, code)
  return (ints, hard)

def runBatch (S T : ℕ) (last : Bool) (Ds : List ℕ) (ws : Array ℕ) : Out := Id.run do
  let W := S * 20
  let y3 := packW W (ws.map fun w => if w &&& useMask 3 = 0 then 1 else 0)
  let y2 := packW W (ws.map fun w => if w &&& useMask 2 = 0 then 1 else 0)
  let mut ints := #[]
  let mut hard := #[]
  let sub := 32
  for k in [0:(ws.size + sub - 1) / sub] do
    let (a, b) := runSub S T last Ds (ws.extract (sub*k) (sub*k+sub)) (sub*k)
    ints := ints ++ a
    hard := hard ++ b
  return ⟨packW 96 ws, y3, y2, ints, hard⟩

def byParent (xs : Array (ℕ × ℕ)) : PL := Id.run do
  let mut out : Array (ℕ × List ℕ) := #[]
  let mut cur : Array ℕ := #[]
  let mut i := 0
  for (x, _) in xs do
    if x / 20 ≠ i then
      if cur.size > 0 then out := out.push (i, cur.toList)
      cur := #[]
      i := x / 20
    cur := cur.push (x % 20)
  if cur.size > 0 then out := out.push (i, cur.toList)
  return out.toList

/-- Split passed lanes over arrays of `N` codes, starting at position `pos`; `f` numbers the arrays. -/
def splitPass (N pos : ℕ) (xs : Array (ℕ × ℕ)) (f : ℕ → ℕ) : List Pass := Id.run do
  let mut out : Array Pass := #[]
  let mut i := 0
  while i < xs.size do
    let k := (pos + i) / N
    let off := (pos + i) % N
    let len := min (N - off) (xs.size - i)
    out := out.push (byParent (xs.extract i (i+len)), off, f k)
    i := i + len
  return out.toList

def chunks (N : ℕ) (xs : Array ℕ) : Array (Array ℕ) :=
  (Array.range ((xs.size + N - 1) / N)).map fun k => xs.extract (N*k) (N*k+N)

/-- Batches for the start codes `ws` (open entries `c`), down to `stop` open entries, `N` parents per batch.
Returns the batches and the arrays that they leave to others: first the parents with `stop` open entries, then the
undecided tables per number of open entries. External array numbers follow the numbers of the batches. -/
def build (S T N : ℕ) (Ds : List ℕ) (c stop : ℕ) (ws : Array ℕ) : List RD × List AD × ℕ := Id.run do
  let mut recs : Array (ℕ × Out × ℕ × ℕ × ℕ) := #[] -- c, out, number of parents, position ints, position hard
  let mut cur := ws
  let mut base : Array (ℕ × ℕ) := #[] -- level, first batch number
  let mut hards : Array (ℕ × Array ℕ) := #[]
  let mut lev := c
  while stop < lev do
    base := base.push (lev, recs.size)
    let mut nxt : Array ℕ := #[]
    let mut hrd : Array ℕ := #[]
    for ch in chunks N cur do
      let o := runBatch S T (lev == 2) Ds ch
      recs := recs.push (lev, o, ch.size, nxt.size, hrd.size)
      nxt := nxt ++ o.ints.map Prod.snd
      hrd := hrd ++ o.hard.map Prod.snd
    hards := hards.push (lev-1, hrd)
    cur := nxt
    lev := lev - 1
  let R := recs.size
  let front := chunks N cur
  let mut exts : Array AD := front.map fun x => (stop, x.size, packW 96 x)
  let mut hbase : Array (ℕ × ℕ) := #[]
  for (l, h) in hards do
    hbase := hbase.push (l, exts.size)
    exts := exts ++ (chunks N h).map fun x => (l, x.size, packW 96 x)
  let mut out : Array RD := #[]
  for j in [0:R] do
    let (l, o, n, pi, ph) := recs[j]!
    let here := j + 1
    let fi := fun k => if l - 1 = stop then R + k - here else ((base.find? (·.1 = l-1)).getD (0, 0)).2 + k - here
    let fh := fun k => R + ((hbase.find? (·.1 = l-1)).getD (0, 0)).2 + k - here
    out := out.push (T, l, n, o.a, o.y3, o.y2, splitPass N pi o.ints fi ++ splitPass N ph o.hard fh)
  return (out.toList, exts.toList, (cur.size))

/-- Unpack an external array. -/
def codes (x : AD) : Array ℕ := (Array.range x.2.1).map fun i => lane 96 x.2.2 i

def hards (g : List RD × List AD × ℕ) : List Arr := g.2.1.map AD.arr

end BB5.Engine


/-! The same check written with explicit recursors: the kernel needs far fewer steps. Every fast function is proved
equal to the function of the soundness proof. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- `hist` with the registers as separate arguments. -/
def runR (full T0 Tx o low mq m31 n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List St → List St :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → List St → List St)
    (fun K A L R C M h => ⟨K, A, L, R, C, M⟩ :: h)
    (fun _ ih K A L R C M h =>
      (fun X => (fun D w => (fun Dm wl => (fun Ll Rl => (fun Rr =>
        ih (nextK mq m31 X) (Nat.add (Nat.land Ll o) (Nat.land Rr o))
          (Nat.add (Nat.shiftRight (Nat.sub Ll (Nat.land Ll o)) 1)
            (Nat.add (Nat.add (Nat.sub L Ll) (Nat.sub L Ll)) (Nat.sub w wl)))
          (Nat.add (Nat.shiftRight (Nat.sub Rr (Nat.land Rr o)) 1) (Nat.add (Nat.add Rl Rl) wl))
          (Nat.add C D) (Nat.lor M X) (⟨K, A, L, R, C, M⟩ :: h))
        (Nat.sub R Rl)) (Nat.land L Dm) (Nat.land R Dm)) (Nat.mul D full) (Nat.land w D))
        (Nat.land (Nat.shiftRight X 11) o) (Nat.land (Nat.shiftRight X 5) o))
        (Nat.add (Nat.land (Nat.mul K 0x41041041041) (Nat.xor T0 (Nat.land Tx (Nat.mul A 0xffffffffffff)))) low)) n

theorem runR_eq (full T0 Tx o low mq m31 n K A L R C M : ℕ) (h : List St) :
    runR full T0 Tx o low mq m31 n K A L R C M h = hist (step full T0 Tx o low mq m31) n ⟨K, A, L, R, C, M⟩ h := by
  induction n generalizing K A L R C M h with
  | zero => rfl
  | succ n ih => rw [hist_succ, step, ← ih]; rfl

def st0 : St := ⟨0, 0, 0, 0, 0, 0⟩

/-- Recursion on the list, so that no nested tails arise. -/
def getR (n : ℕ) (h : List St) : St :=
  List.rec (motive := fun _ => ℕ → St) (fun _ => st0)
    (fun s _ ih n => Nat.rec (motive := fun _ => St) s (fun m _ => ih m) n) h n

theorem getR_eq (n : ℕ) (h : List St) : getR n h = get h n := by
  induction h generalizing n with
  | nil => cases n <;> rfl
  | cons s t ih =>
    cases n with
    | zero => rfl
    | succ n => exact ih n

def loopsR (S1 full1 o : ℕ) (h : List St) (z : St) (Ds : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun D _ ih => Nat.lor (loopD S1 full1 o D z (getR D h)) ih) Ds

theorem loopsR_eq (S1 full1 o : ℕ) (h : List St) (z : St) (Ds : List ℕ) :
    loopsR S1 full1 o h z Ds = loops S1 full1 o (get h) z Ds := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih => rw [loops, ← ih, ← getR_eq]; rfl

def lenR (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun _ _ ih => Nat.succ ih) l
theorem lenR_eq (l : List ℕ) : lenR l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.length_cons, ← ih]; rfl

def totalR (xs : PL) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.add (lenR x.2) ih) xs
theorem totalR_eq (xs : PL) : totalR xs = total xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [total, ← ih, ← lenR_eq]; rfl

def lanesR (S : ℕ) (ms : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun m _ ih => Nat.lor (Nat.shiftLeft 1 (Nat.mul S m)) ih) ms
theorem lanesR_eq (S : ℕ) (ms : List ℕ) : lanesR S ms = lanes20 S ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => rw [lanes20, ← ih]; rfl

def pmask1R (S : ℕ) (xs : PL) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun x _ ih => Nat.lor (Nat.shiftLeft (lanesR S x.2) (Nat.mul (Nat.mul S 20) x.1)) ih) xs
theorem pmask1R_eq (S : ℕ) (xs : PL) : pmask1R S xs = pmask1 S xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [pmask1, ← ih, ← lanesR_eq]; rfl

def pmaskR (S : ℕ) (ps : List Pass) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ ih => Nat.lor (pmask1R S q.1) ih) ps
theorem pmaskR_eq (S : ℕ) (ps : List Pass) : pmaskR S ps = pmask S ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih => rw [pmask, ← ih, ← pmask1R_eq]; rfl

/-- `a && b` that looks at `b` only when needed. -/
def both (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
theorem both_eq (a b : Bool) : both a b = (a && b) := by cases a <;> rfl

def pass20R (a B i : ℕ) (ms : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun m _ ih j => both (Nat.ble (Nat.succ m) 20)
      (both (Nat.beq (Nat.add (wcode a i) (Nat.mul (plc m) (wmul a i))) (wcode B j)) (ih (Nat.succ j)))) ms
theorem pass20R_eq (a B i : ℕ) (ms : List ℕ) (j : ℕ) : pass20R a B i ms j = pass20 a B i ms j := by
  induction ms generalizing j with
  | nil => rfl
  | cons m ms ih =>
    rw [pass20, ← ih, Bool.and_assoc, ← both_eq, ← both_eq]
    rfl

def passLR (a B : ℕ) (xs : PL) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun x _ ih j => both (pass20R a B x.1 x.2 j) (ih (Nat.add j (lenR x.2)))) xs
theorem passLR_eq (a B : ℕ) (xs : PL) (j : ℕ) : passLR a B xs j = passL a B xs j := by
  induction xs generalizing j with
  | nil => rfl
  | cons x xs ih => rw [passL, ← ih, ← both_eq, ← pass20R_eq, ← lenR_eq]; rfl

def passesR (a : ℕ) (ps : List Pass) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun q _ ih => both (passLR a q.2.2 q.1 q.2.1) ih) ps
theorem passesR_eq (a : ℕ) (ps : List Pass) : passesR a ps = passes a ps := by
  induction ps with
  | nil => rfl
  | cons x xs ih => rw [passes, ← ih, ← both_eq, ← passLR_eq]; rfl

def vecR (S : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun m ih => Nat.add ih (Nat.shiftLeft (f m) (Nat.mul S m))) n
theorem vecR_eq (S : ℕ) (f : ℕ → ℕ) (n : ℕ) : vecR S f n = vec S f n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [vec, ← ih]; rfl

/-- `lane 96 a` with raw operations. -/
def lane96 (a i : ℕ) : ℕ := Nat.mod (Nat.shiftRight a (Nat.mul 96 i)) 0x1000000000000000000000000

def chkF (S T N : ℕ) (last : Bool) (Ds : List ℕ) (a Y3 Y2 : ℕ) (ps : List Pass) : Bool :=
  let W := Nat.mul S 20
  let A := vecR W (lane96 a) N
  let n := Nat.mul 20 N
  let o := ones S n
  let p := ones W N
  let t0 := pA p A 0 0x3ffffffffff
  let t1 := pA p A 42 0x3ffffffffff
  let h0 := pA p A 84 31
  let h1 := pA p A 89 31
  let r := ones S 20
  let mv := vecR S mvf 20
  let T0 := tabs r mv t0 h0
  let T1 := tabs r mv t1 h1
  let H := runR (Nat.sub (Nat.shiftLeft 1 S) 1) T0 (Nat.xor T0 T1) o (Nat.mul o 0x7df7df7df7df)
    (Nat.mul o 0x1041041) (Nat.mul o 31) T o 0 0 0 0 0 []
  let z := getR 0 H
  let al := bitAt o (Nat.add z.K (Nat.mul o 31)) 5
  let lp := Nat.land al (loopsR (Nat.sub S 1) (Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1) o H z Ds)
  let ok0 := bif last then Nat.lor lp (Nat.sub o al) else lp
  Nat.ble 63 S && Nat.ble S 0x2000 && Nat.blt T S && Ds.all (fun D => Nat.ble 1 D && Nat.ble D T) &&
  wf p A t0 t1 h0 h1 &&
  Nat.beq (Nat.land (Nat.shiftRight z.M 47) p) p &&
  symOK p A Y3 (useMask 3) && symOK p A Y2 (useMask 2) && passesR a ps &&
  Nat.beq (Nat.lor (Nat.lor ok0 (Nat.lor (Nat.mul Y3 (vecR S (ind 16) 20)) (Nat.mul Y2 (vecR S (ind 12) 20))))
    (pmaskR S ps)) o

theorem chkF_eq (S T N : ℕ) (last : Bool) (Ds : List ℕ) (a Y3 Y2 : ℕ) (ps : List Pass) :
    chkF S T N last Ds a Y3 Y2 ps = chk S T N last Ds a Y3 Y2 ps := by
  have e : lane96 a = lane 96 a := rfl
  unfold chkF chk
  simp only [vecR_eq, runR_eq, getR_eq, loopsR_eq, passesR_eq, pmaskR_eq, e]

/-! ### Groups with one list of arrays -/

def nthR (n : ℕ) (l : List AD) : AD :=
  List.rec (motive := fun _ => ℕ → AD) (fun _ => (0, 0, 0))
    (fun x _ ih n => Nat.rec (motive := fun _ => AD) x (fun m _ => ih m) n) l n

def okA (x : AD) : Prop := x.arr.ok

theorem okA_zero : okA (0, 0, 0) := fun i hi => absurd hi (Nat.not_lt_zero i)

theorem nthR_nil (n : ℕ) : nthR n [] = (0, 0, 0) := rfl

theorem nthR_ok {xs : List AD} (h : ∀ x ∈ xs, okA x) (n : ℕ) : okA (nthR n xs) := by
  induction xs generalizing n with
  | nil => rw [nthR_nil]; exact okA_zero
  | cons x xs ih =>
    cases n with
    | zero => exact h x List.mem_cons_self
    | succ n => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) n

theorem nthR_drop (k n : ℕ) (xs : List AD) : nthR (k + n) xs = nthR n (xs.drop k) := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega]
    cases xs with
    | nil => rw [nthR_nil, List.drop_nil, nthR_nil]
    | cons x xs => exact ih xs

/-- Batch data: masks for unused states and the passed successors, with the number of the target array. -/
abbrev BD := ℕ × ℕ × List Pass
/-- All arrays (first those that the batches decide, then the left-over ones), and the batches. -/
abbrev Group := List AD × List BD

def fitsR (c j : ℕ) (E : List AD) (ps : List Pass) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun p _ ih => both (Nat.ble (Nat.succ j) p.2.2)
    (both (Nat.ble c (nthR p.2.2 E).1) (both (Nat.ble (Nat.add p.2.1 (totalR p.1)) (nthR p.2.2 E).2.1) ih))) ps

def resolve (E : List AD) (ps : List Pass) : List Pass :=
  List.rec (motive := fun _ => List Pass) [] (fun p _ ih => (p.1, p.2.1, (nthR p.2.2 E).2.2) :: ih) ps

def chkB (S T : ℕ) (Ds : List ℕ) (E : List AD) (j : ℕ) (b : BD) : Bool :=
  both (Nat.ble 2 (nthR j E).1) (both (fitsR (Nat.sub (nthR j E).1 1) j E b.2.2)
    (chkF S T (nthR j E).2.1 (Nat.beq (nthR j E).1 2) Ds (nthR j E).2.2 b.1 b.2.1 (resolve E b.2.2)))

def chkW (S T : ℕ) (Ds : List ℕ) (E : List AD) (bs : List BD) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun b _ ih j => both (chkB S T Ds E j b) (ih (Nat.succ j))) bs

theorem both_true {a b : Bool} (h : both a b = true) : a = true ∧ b = true := by
  rw [both_eq] at h; exact Bool.and_eq_true_iff.mp h

theorem fitsR_mem {c j : ℕ} {E : List AD} {ps : List Pass} (h : fitsR c j E ps = true) :
    ∀ p ∈ ps, j < p.2.2 ∧ c ≤ (nthR p.2.2 E).1 ∧ p.2.1 + total p.1 ≤ (nthR p.2.2 E).2.1 := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons q ps ih =>
    obtain ⟨h1, h⟩ := both_true h
    obtain ⟨h2, h⟩ := both_true h
    obtain ⟨h3, h⟩ := both_true h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, ?_⟩
      rw [← totalR_eq]
      exact Nat.le_of_ble_eq_true h3
    · exact ih h p hp

theorem resolve_mem {E : List AD} {ps : List Pass} {q : Pass} (h : q ∈ resolve E ps) :
    ∃ p ∈ ps, q = (p.1, p.2.1, (nthR p.2.2 E).2.2) := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨p, List.mem_cons_self, rfl⟩
    · obtain ⟨p', h1, h2⟩ := ih h
      exact ⟨p', List.mem_cons_of_mem _ h1, h2⟩

theorem chkB_sound {S T : ℕ} {Ds : List ℕ} {E : List AD} {j : ℕ} {b : BD} (h : chkB S T Ds E j b = true)
    (later : ∀ k, j < k → okA (nthR k E)) : okA (nthR j E) := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨h2, h⟩ := both_true h
  have h1 := Nat.le_of_ble_eq_true h1
  rw [chkF_eq] at h
  intro i hi
  have hc : (nthR j E).1 = (Nat.sub (nthR j E).1 1) + 1 := by change (nthR j E).1 = ((nthR j E).1 - 1) + 1; omega
  change Good (nthR j E).1 (lane 96 (nthR j E).2.2 i)
  rw [hc]
  refine chk_sound h (fun hl => ?_) ?_ i hi
  · have := beq_eq hl
    change (nthR j E).1 - 1 ≤ 1
    omega
  · intro q hq k k1 k2
    obtain ⟨p, hp, rfl⟩ := resolve_mem hq
    obtain ⟨f1, f2, f3⟩ := fitsR_mem h2 p hp
    simp only at k1 k2 ⊢
    exact Good.mono f2 (later _ f1 k (by change k < (nthR p.2.2 E).2.1; omega))

theorem chkW_sound {S T : ℕ} {Ds : List ℕ} {E : List AD} {bs : List BD} {j : ℕ} (h : chkW S T Ds E bs j = true)
    (ext : ∀ k, j + bs.length ≤ k → okA (nthR k E)) : ∀ k, j ≤ k → okA (nthR k E) := by
  induction bs generalizing j with
  | nil => intro k hk; exact ext k (by simpa using hk)
  | cons b bs ih =>
    obtain ⟨h1, h2⟩ := both_true h
    have later := ih (j := j+1) h2 (fun k hk => ext k (by simp only [List.length_cons]; omega))
    intro k hk
    rcases Nat.lt_or_ge j k with hj | hj
    · exact later k hj
    · have : k = j := by omega
      subst this
      exact chkB_sound h1 later

/-- The arrays that a group leaves to others. -/
def rest (g : Group) : List AD := g.1.drop g.2.length

/-- The list starts with the arrays `xs`. -/
def startsW : List AD → List AD → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => both (Nat.beq y.1 x.1) (both (Nat.beq y.2.1 x.2.1) (both (Nat.beq y.2.2 x.2.2) (startsW xs ys)))

/-- The group is checked and its first arrays are `xs`. -/
def DecW (S T : ℕ) (Ds : List ℕ) (g : Group) (xs : List AD) : Prop :=
  both (startsW xs g.1) (chkW S T Ds g.1 g.2 0) = true

theorem startsW_mem {xs E : List AD} (h : startsW xs E = true) : ∀ x ∈ xs, ∃ n, nthR n E = x := by
  induction xs generalizing E with
  | nil => intro x hx; cases hx
  | cons y ys ih =>
    cases E with
    | nil => cases h
    | cons z E =>
      obtain ⟨h1, h⟩ := both_true h
      obtain ⟨h2, h⟩ := both_true h
      obtain ⟨h3, h⟩ := both_true h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨0, Prod.ext (beq_eq h1) (Prod.ext (beq_eq h2) (beq_eq h3))⟩
      · obtain ⟨n, hn⟩ := ih h x hx
        exact ⟨n+1, hn⟩

theorem decW_ok {S T : ℕ} {Ds : List ℕ} {g : Group} {xs : List AD} (h : DecW S T Ds g xs) (H : ∀ y ∈ rest g, okA y) :
    ∀ x ∈ xs, okA x := by
  obtain ⟨h1, h2⟩ := both_true h
  intro x hx
  obtain ⟨n, rfl⟩ := startsW_mem h1 x hx
  refine chkW_sound h2 (fun k hk => ?_) n (Nat.zero_le n)
  obtain ⟨n, rfl⟩ : ∃ n, k = g.2.length + n := ⟨k - g.2.length, by omega⟩
  rw [nthR_drop]
  exact nthR_ok H n

/-- All codes of a list of arrays. -/
def codesL (xs : List AD) : Array ℕ := xs.foldl (fun acc x => acc ++ codes x) #[]

/-- Data of `build` in this form. -/
def conv (x : List RD × List AD × ℕ) : Group := Id.run do
  let mut bs : Array BD := #[]
  let mut own : Array AD := #[]
  for (_, c, n, a, y3, y2, ps) in x.1 do
    let j := own.size
    own := own.push (c, n, a)
    bs := bs.push (y3, y2, ps.map fun (p, off, k) => (p, off, k + j + 1))
  return (own.toList ++ x.2.1, bs.toList)

end BB5.Engine


/-! Second pass: given tables (no successors) with longer runs on wider lanes, and splitting a list of tables. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Half table number `off + i` of an array: `c = 0` for scanned symbol 0, `c = 42` for scanned symbol 1. -/
def half (a off c i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight a (Nat.add (Nat.mul 96 (Nat.add off i)) c)) 0x40000000000

def chkD (S T N off : ℕ) (last : Bool) (Ds : List ℕ) (a : ℕ) : Bool :=
  let o := ones S N
  let T0 := vecR S (half a off 0) N
  let T1 := vecR S (half a off 42) N
  let H := runR (Nat.sub (Nat.shiftLeft 1 S) 1) T0 (Nat.xor T0 T1) o (Nat.mul o 0x7df7df7df7df)
    (Nat.mul o 0x1041041) (Nat.mul o 31) T o 0 0 0 0 0 []
  let z := getR 0 H
  let al := bitAt o (Nat.add z.K (Nat.mul o 31)) 5
  let lp := Nat.land al (loopsR (Nat.sub S 1) (Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1) o H z Ds)
  Nat.ble 63 S && Nat.ble S 0x2000 && Nat.blt T S && Ds.all (fun D => Nat.ble 1 D && Nat.ble D T) &&
  Nat.beq (bif last then Nat.lor lp (Nat.sub o al) else lp) o

theorem chkD_sound {S T N off c : ℕ} {last : Bool} {Ds : List ℕ} {a : ℕ} (ok : chkD S T N off last Ds a = true)
    (hlast : last = true → c ≤ 1) {i : ℕ} (hi : i < N) {tb : Program 5} (code : enc tb = wcode a (off + i))
    (card : (holes tb).card ≤ c) : TB tb := by
  unfold chkD at ok
  simp only [vecR_eq, vec_eq, runR_eq, getR_eq, loopsR_eq, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := ok
  have hS : 63 ≤ S := Nat.le_of_ble_eq_true g1
  have hS' : S ≤ 0x2000 := Nat.le_of_ble_eq_true g2
  have hT : T < S := by rwa [Nat.blt_eq] at g3
  have hD : ∀ D ∈ Ds, 1 ≤ D ∧ D ≤ T := by
    intro D h
    obtain ⟨x, y⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp g4 D h)
    exact ⟨Nat.le_of_ble_eq_true x, Nat.le_of_ble_eq_true y⟩
  have pos : 0 < S := by omega
  have p48' := p48 hS
  have oneS : 1 < 2^S := Nat.one_lt_two_pow (by omega)
  set τ0 := half a off 0 with hτ0
  set τ1 := half a off 42 with hτ1
  have b0 : ∀ i, τ0 i < 2^48 := fun i => (Nat.mod_lt _ (by decide)).trans (by decide : 0x40000000000 < 2^48)
  have b1 : ∀ i, τ1 i < 2^48 := fun i => (Nat.mod_lt _ (by decide)).trans (by decide : 0x40000000000 < 2^48)
  have bx : ∀ i, τ0 i ^^^ τ1 i < 2^48 := fun i => Nat.xor_lt_two_pow (b0 i) (b1 i)
  have em : ∀ c, Nat.mul (pk S (fun _ => 1) N) c = pk S (fun _ => c) N := fun c => by
    rw [show Nat.mul (pk S (fun _ => 1) N) c = pk S (fun _ => 1) N * c from rfl, pk_mul]; simp
  have ex : Nat.xor (pk S τ0 N) (pk S τ1 N) = pk S (fun i => τ0 i ^^^ τ1 i) N :=
    pk_xor pos (fun i => (b0 i).trans p48') (fun i => (b1 i).trans p48') _
  have ei : (⟨pk S (fun _ => 1) N, 0, 0, 0, 0, 0⟩ : St) = pkS S N fun _ => init1 := by simp only [pkS, init1, pk_zero]
  have efull : Nat.sub (Nat.shiftLeft 1 S) 1 = 2^S - 1 := congrArg (· - 1) (Nat.one_shiftLeft S)
  have efull1 : Nat.sub (Nat.shiftLeft 1 (Nat.sub S 1)) 1 = 2^(S-1) - 1 := congrArg (· - 1) (Nat.one_shiftLeft (S-1))
  rw [ones_eq pos, ex, em, em, em, efull, ei] at g5
  set F := step (2^S-1) (pk S τ0 N) (pk S (fun i => τ0 i ^^^ τ1 i) N) (pk S (fun _ => 1) N)
    (pk S (fun _ => 0x7df7df7df7df) N) (pk S (fun _ => 0x1041041) N) (pk S (fun _ => 31) N) with hF
  set g := get (hist F T (pkS S N fun _ => init1) []) with hgdef
  have hg : ∀ D ≤ T, g D = pkS S N fun i => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T-D] init1 := by
    intro D h
    rw [hgdef, get_hist F T D h, hF, iter_pk hS b0 bx _ (by omega)]
  obtain ⟨l1, l2⟩ := loops_pk hS hT hS' τ0 (fun i => τ0 i ^^^ τ1 i) Ds hD hg
  rw [efull1, show Nat.sub S 1 = S - 1 from rfl, l1] at g5
  set z : ℕ → St := fun i => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T] init1 with hz
  have bz : ∀ i, Bd T (z i) := fun i => run_bd T hT.le
  rw [hg 0 (Nat.zero_le _)] at g5
  simp only [Nat.sub_zero] at g5
  have w84 : ∀ x : ℕ, x % 0x1000000000000000000000 % 0x40000000000 = x % 0x40000000000 := fun x => by omega
  have t0 : τ0 i = hwm tb none 0 := by
    rw [hwm_none, ← (enc_low tb).1, code]
    exact (w84 _).symm
  have t1 : τ1 i = hwm tb none 1 := by
    rw [hwm_none, ← (enc_low tb).2, code]
    change (a >>> (96*(off+i) + 42)) % 0x40000000000 = (a >>> (96*(off+i))) % 0x1000000000000000000000 / 2^42
    rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 42]
    omega
  have e := congrArg (fun x => Nat.testBit x (S*i)) (beq_eq g5)
  have o1 : (pk S (fun _ => 1) N).testBit (S*i) = true := by rw [lane_bit pos (fun _ => oneS)]; simp [hi]
  let al : ℕ → ℕ := fun j => (((z j).K + 31) >>> 5) &&& 1
  have eal : bitAt (pk S (fun _ => 1) N) (Nat.add (pkS S N z).K (pk S (fun _ => 31) N)) 5 = pk S al N := by
    change ((pk S (fun j => (z j).K) N + pk S (fun _ => 31) N) >>> 5) &&& _ = _
    rw [pk_add, pk_shr_land (by omega) (fun j => by have := (bz j).K; omega) (fun _ => Nat.one_lt_two_pow (by omega))]
  have bal : ∀ j, al j ≤ 1 := fun j => Nat.and_le_right
  have alive : (al i).testBit 0 = true → (z i).K ≠ 0 := by
    intro h k
    simp only [al, k] at h
    exact absurd h (by decide)
  have dead : (1 - al i).testBit 0 = true → (z i).K = 0 := by
    intro h
    by_contra k
    have : al i = 1 := by
      have := (bz i).K
      change (((z i).K + 31) >>> 5) &&& 1 = 1
      rw [Nat.shiftRight_eq_div_pow, show ((z i).K + 31) / 2^5 = 1 by omega]
      rfl
    rw [this] at h
    exact absurd h (by decide)
  simp only [o1] at e
  rw [eal] at e
  have good : ∀ h : (Nat.land (pk S al N) (pk S (fun i => loops (S-1) (2^(S-1)-1) 1
      (fun D => (lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T-D] init1) ((lstep S (τ0 i) (τ0 i ^^^ τ1 i))^[T] init1) Ds) N)).testBit (S*i) = true,
      TB tb := by
    intro h
    rw [show ∀ x y : ℕ, Nat.land x y = x &&& y from fun _ _ => rfl, Nat.testBit_and, lane_bit pos (fun j => by have := bal j; omega),
      lane_bit pos (fun j => by have := l2 j; omega)] at h
    simp only [Bool.and_eq_true] at h
    have k1 := alive h.1.2
    have k2 := h.2.2
    simp only [hz, t0, t1] at k1 k2
    refine alive_lane hS hS' hT hD k1 fun k => ?_
    rw [k] at k2
    simp at k2
  cases last with
  | false => exact good e
  | true =>
    simp only [cond_true, show ∀ x y : ℕ, Nat.lor x y = x ||| y from fun _ _ => rfl, Nat.testBit_or, Bool.or_eq_true] at e
    rcases e with e | e
    · exact good e
    · rw [show Nat.sub (pk S (fun _ => 1) N) (pk S al N) = pk S (fun j => 1 - al j) N from pk_sub _ _ _ (fun j _ => bal j),
        lane_bit pos (fun j => by omega)] at e
      have k := dead (Bool.and_eq_true_iff.mp e).2
      simp only [hz, t0, t1] at k
      exact stuck_lane hT hS' (le_trans card (hlast rfl)) k

/-! ### Data for the second pass -/

end BB5.Engine

/-! One kernel check for many finite-automaton certificates: lane `i` (bit `i` of every number) is one table.
`Mis q a`, `L q a t b`, `R q a t b` are the lanes whose entry `(q, a)` is missing, or goes to state `t`, writes `b` and
moves left or right; `F a l l'` are the lanes whose left automaton goes from `l` to `l'` on `a`. The relation on the
right half tape is computed by iteration; only the final closure test has to be trusted, and `lane_sound` proves it. -/

namespace RegLane

open Turing Turing.BusyBeaver BeaverBound

section Ops

noncomputable def nth {α : Type} (d : α) (l : List α) (i : ℕ) : α :=
  @List.rec α (fun _ => ℕ → α) (fun _ => d) (fun x _ ih i => @Nat.rec (fun _ => α) x (fun j _ => ih j) i) l i

noncomputable def orL {α : Type} (l : List α) (f : α → ℕ) : ℕ :=
  @List.rec α (fun _ => ℕ) 0 (fun x _ ih => Nat.lor (f x) ih) l

noncomputable def fold {α β : Type} (f : α → β → β) (l : List α) (b : β) : β :=
  @List.rec α (fun _ => β → β) (fun b => b) (fun x _ ih b => ih (f x b)) l b

/-- `acc ||| (m &&& row)`, elementwise -/
noncomputable def orAnd (m : ℕ) (row : List ℕ) : List ℕ → List ℕ :=
  @List.rec ℕ (fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun x _ ih acc => @List.rec ℕ (fun _ => List ℕ) [] (fun y ys _ => Nat.lor y (Nat.land m x) :: ih ys) acc) row

/-- row vector times matrix, added to `z` -/
noncomputable def mulRow (z r : List ℕ) (M : List (List ℕ)) : List ℕ :=
  @List.rec ℕ (fun _ => List (List ℕ) → List ℕ → List ℕ) (fun _ acc => acc)
    (fun x _ ih M acc => @List.rec (List ℕ) (fun _ => List ℕ) acc
      (fun row rows _ => ih rows (bif Nat.beq x 0 then acc else orAnd x row acc)) M) r M z

/-- lanes of `m` where some entry of `x` is set and the same entry of `y` is not -/
noncomputable def miss (m : ℕ) (x y : List ℕ) : ℕ :=
  @List.rec ℕ (fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun a _ ih y => @List.rec ℕ (fun _ => ℕ) (Nat.lor (Nat.land m a) (ih []))
      (fun b bs _ => Nat.lor (Nat.xor (Nat.land m a) (Nat.land (Nat.land m a) b)) (ih bs)) y) x y

noncomputable def lacks (m y : ℕ) : ℕ := Nat.xor m (Nat.land m y)

variable {α : Type}

theorem nth_eq (d : α) (l : List α) (i : ℕ) : nth d l i = l.getD i d := by
  induction l generalizing i with
  | nil => simp [nth]
  | cons x l ih => cases i with
    | zero => simp [nth]
    | succ i => simpa [nth] using ih i

theorem orL_false {l : List α} {f : α → ℕ} {i : ℕ} (h : (orL l f).testBit i = false) :
    ∀ x ∈ l, (f x).testBit i = false := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h' : (f x ||| orL l f).testBit i = false := h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at h'
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h'.1
    · exact ih h'.2 y hy

theorem orAnd_cons (m x y : ℕ) (row ys : List ℕ) :
    orAnd m (x :: row) (y :: ys) = (y ||| (m &&& x)) :: orAnd m row ys := rfl

theorem orAnd_length (m : ℕ) (row acc : List ℕ) : (orAnd m row acc).length = acc.length := by
  induction row generalizing acc with
  | nil => rfl
  | cons x row ih => cases acc with
    | nil => rfl
    | cons y ys => rw [orAnd_cons, List.length_cons, ih, List.length_cons]

theorem orAnd_left {m i u : ℕ} {row acc : List ℕ} (h : (acc.getD u 0).testBit i = true) :
    ((orAnd m row acc).getD u 0).testBit i = true := by
  induction row generalizing acc u with
  | nil => exact h
  | cons x row ih => cases acc with
    | nil => simp at h
    | cons y ys => cases u with
      | zero => rw [orAnd_cons]; simp only [List.getD_cons_zero] at h ⊢; rw [Nat.testBit_or, h, Bool.true_or]
      | succ u => rw [orAnd_cons]; simp only [List.getD_cons_succ] at h ⊢; exact ih h

theorem orAnd_right {m i u : ℕ} {row acc : List ℕ} (hu : u < acc.length) (hm : m.testBit i = true)
    (h : (row.getD u 0).testBit i = true) : ((orAnd m row acc).getD u 0).testBit i = true := by
  induction row generalizing acc u with
  | nil => simp at h
  | cons x row ih => cases acc with
    | nil => simp at hu
    | cons y ys => cases u with
      | zero =>
        rw [orAnd_cons]; simp only [List.getD_cons_zero] at h ⊢
        rw [Nat.testBit_or, Nat.testBit_and, hm, h, Bool.and_true, Bool.or_true]
      | succ u => rw [orAnd_cons]; simp only [List.getD_cons_succ] at h ⊢; exact ih (by simpa using hu) h

theorem lacks_false {m y i : ℕ} (h : (lacks m y).testBit i = false) (hm : m.testBit i = true) :
    y.testBit i = true := by
  have h' : (m ^^^ (m &&& y)).testBit i = false := h
  rw [Nat.testBit_xor, Nat.testBit_and, hm, Bool.true_and] at h'
  simpa using h'

end Ops

/-- A batch of tables and of left automata with `D` states. -/
structure Batch where
  D : ℕ
  DS : List ℕ
  z : List ℕ
  all : ℕ
  Mis : List (List ℕ)
  L : List (List (List (List ℕ)))
  R : List (List (List (List ℕ)))
  F : List (List (List ℕ))

namespace Batch

variable (β : Batch)

noncomputable def mis (q a : ℕ) : ℕ := nth 0 (nth [] β.Mis q) a
noncomputable def lft (q a t b : ℕ) : ℕ := nth 0 (nth [] (nth [] (nth [] β.L q) a) t) b
noncomputable def rgt (q a t b : ℕ) : ℕ := nth 0 (nth [] (nth [] (nth [] β.R q) a) t) b
noncomputable def nxt (a l l' : ℕ) : ℕ := nth 0 (nth [] (nth [] β.F a) l) l'
noncomputable def node (q l : ℕ) : ℕ := Nat.succ (Nat.add (Nat.mul q β.D) l)
noncomputable def sel (a : ℕ) (E G : List (List ℕ)) : List (List ℕ) := @Nat.rec (fun _ => List (List ℕ)) E (fun _ _ => G) a
/-- read `a₁` in state `(t, l₁)`, then `b` -/
noncomputable def two (E G : List (List ℕ)) (t l₁ a₁ b : ℕ) : List ℕ :=
  mulRow β.z (nth [] (sel a₁ E G) (β.node t l₁)) (sel b E G)

/-- Lanes where `E` (symbol 0), `G` (symbol 1) or `B` (nodes met on blanks) violates a condition. -/
noncomputable def bad (E G : List (List ℕ)) (B : List ℕ) : ℕ :=
  Nat.lor (nth 0 B 0) (Nat.lor (lacks β.all (nth 0 B (β.node 0 0)))
  (Nat.lor (miss β.all (mulRow β.z B E) B)
  (orL [0, 1] fun a => Nat.lor (lacks β.all (nth 0 (nth [] (sel a E G) 0) 0))
    (orL [0, 1, 2, 3, 4] fun q => orL β.DS fun l =>
      Nat.lor (lacks (β.mis q a) (nth 0 (nth [] (sel a E G) (β.node q l)) 0))
      (orL [0, 1, 2, 3, 4] fun t => orL [0, 1] fun b =>
        Nat.lor (orL β.DS fun l' => lacks (Nat.land (β.rgt q a t b) (β.nxt b l l'))
            (nth 0 (nth [] (sel a E G) (β.node q l)) (β.node t l')))
          (orL β.DS fun l₁ => orL [0, 1] fun a₁ =>
            bif Nat.beq (Nat.land (β.lft q a t b) (β.nxt a₁ l₁ l)) 0 then 0 else
              miss (Nat.land (β.lft q a t b) (β.nxt a₁ l₁ l)) (β.two E G t l₁ a₁ b)
                (nth [] (sel a E G) (β.node q l))))))))

/-- Lane `i` holds the table `tb` and the automaton `next`. -/
structure Holds (i : ℕ) (tb : Program 5) (next : Fin 2 → Fin β.D → Fin β.D) : Prop where
  all : β.all.testBit i = true
  mis : ∀ (q : Fin 5) (a : Fin 2), tb.get (q, a) = none → (β.mis q.val a.val).testBit i = true
  lft : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m → m.left = true →
    (β.lft q.val a.val m.state.val m.write.val).testBit i = true
  rgt : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m → m.left = false →
    (β.rgt q.val a.val m.state.val m.write.val).testBit i = true
  nxt : ∀ (a : Fin 2) (l : Fin β.D), (β.nxt a.val l.val (next a l).val).testBit i = true

end Batch

/-- The subset construction for any relation that satisfies the conditions of a certificate. -/
theorem tabReg_of_rel {D : ℕ} (tb : Program 5) (next : Fin 2 → Fin D → Fin D) (l₀ : Fin D) (h₀ : next 0 l₀ = l₀)
    (edge : Option (Fin 5 × Fin D) → Fin 2 → Option (Fin 5 × Fin D) → Prop) (blank : Option (Fin 5 × Fin D) → Prop)
    (edge_none : ∀ a q, edge none a q ↔ q = none) (hstart : blank (some (0, l₀))) (hsink : ¬ blank none)
    (hclosed : ∀ p q, blank p → edge p 0 q → blank q)
    (hmis : ∀ q a l, tb.get (q, a) = none → edge (some (q, l)) a none)
    (hright : ∀ q a l m, tb.get (q, a) = some m → m.left = false → edge (some (q, l)) a (some (m.state, next m.write l)))
    (hleft : ∀ q a m, tb.get (q, a) = some m → m.left = true → ∀ l' a' s t, edge (some (m.state, l')) a' s →
      edge s m.write t → edge (some (q, next a' l')) a t) : TabReg tb := by
  classical
  let N := Option (Fin 5 × Fin D)
  let g : Fin 2 → Set N → Set N := fun a X => {p | ∃ q, edge p a q ∧ q ∈ X}
  let B : Set N := {p | ∃ k, (g 0)^[k] {none} p}
  have hB : g 0 B = B := by
    ext p
    constructor
    · rintro ⟨q, hq, k, hk⟩
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact ⟨q, hq, hk⟩
    · rintro ⟨k, hk⟩
      cases k with
      | zero =>
        obtain rfl : p = none := hk
        exact ⟨none, (edge_none 0 none).mpr rfl, 0, rfl⟩
      | succ k =>
        rw [Function.iterate_succ_apply'] at hk
        obtain ⟨q, hq, hk⟩ := hk
        exact ⟨q, hq, k, hk⟩
  have safe : ∀ p : N, blank p → p ∉ B := by
    rintro p hp ⟨k, hk⟩
    induction k generalizing p with
    | zero =>
      obtain rfl : p = none := hk
      exact hsink hp
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hk
      obtain ⟨q, hq, hk⟩ := hk
      exact ih q (hclosed p q hp hq) hk
  refine ⟨Fin D, Set N, inferInstance, inferInstance, l₀, B, next, g,
    fun q a l X => none ∈ X ∧ some (q, l) ∉ g a X, h₀, hB, ⟨⟨0, rfl⟩, ?_⟩, ?_⟩
  · rw [hB]
    exact safe _ hstart
  rintro q a l X ⟨hX, hq⟩
  have sink_mem : ∀ a, none ∈ g a X := fun a => ⟨none, (edge_none a none).mpr rfl, hX⟩
  cases hget : tb.get (q, a) with
  | none => exact (hq ⟨none, hmis q a l hget, hX⟩).elim
  | some m =>
    refine ⟨m, rfl, ?_⟩
    cases hdir : m.left with
    | false =>
      refine Or.inl ⟨rfl, fun a' X' hX' => ⟨?_, ?_⟩⟩
      · rw [← hX'] at hX
        obtain ⟨p, hp, hmem⟩ := hX
        rwa [(edge_none a' p).mp hp] at hmem
      · rw [hX']
        exact fun h => hq ⟨_, hright q a l m hget hdir, h⟩
    | true =>
      refine Or.inr ⟨rfl, fun a' l' hl' => ⟨sink_mem _, ?_⟩⟩
      rintro ⟨s, hs, t, ht, hmem⟩
      exact hq ⟨t, hl' ▸ hleft q a m hget hdir l' a' s t hs ht, hmem⟩

/-! Finding the relation: iterate from the forced edges. Nothing about this part has to be proved. -/

namespace Batch

variable (β : Batch)

noncomputable def ok (l : List ℕ) : Bool := @List.rec ℕ (fun _ => Bool) true (fun x _ ih => bif Nat.ble x x then ih else false) l
noncomputable def okM (l : List (List ℕ)) : Bool := @List.rec _ (fun _ => Bool) true (fun x _ ih => bif ok x then ih else false) l

/-- the row of the halting node, then the rows `(q, l)` -/
noncomputable def rows (f : ℕ → ℕ → List ℕ) : List (List ℕ) :=
  (β.all :: (@List.rec ℕ (fun _ => List ℕ) [] (fun _ t _ => t) β.z)) ::
    @List.rec ℕ (fun _ => List (List ℕ)) [] (fun q _ ih => @List.rec ℕ (fun _ => List (List ℕ)) ih (fun l _ ih2 => f q l :: ih2) β.DS)
      [0, 1, 2, 3, 4]

noncomputable def init (a : ℕ) : List (List ℕ) :=
  β.rows fun q l => β.mis q a :: @List.rec ℕ (fun _ => List ℕ) []
    (fun t _ ih => @List.rec ℕ (fun _ => List ℕ) ih
      (fun l2 _ ih2 => Nat.lor (Nat.land (β.rgt q a t 0) (β.nxt 0 l l2)) (Nat.land (β.rgt q a t 1) (β.nxt 1 l l2)) :: ih2) β.DS)
    [0, 1, 2, 3, 4]

noncomputable def stepRow (E G : List (List ℕ)) (a q l : ℕ) (old : List ℕ) : List ℕ :=
  fold (fun t acc => fold (fun b acc => bif Nat.beq (β.lft q a t b) 0 then acc else
    fold (fun l₁ acc => fold (fun a₁ acc => bif Nat.beq (Nat.land (β.lft q a t b) (β.nxt a₁ l₁ l)) 0 then acc else
      orAnd (Nat.land (β.lft q a t b) (β.nxt a₁ l₁ l)) (β.two E G t l₁ a₁ b) acc) [0, 1] acc) β.DS acc) [0, 1] acc)
    [0, 1, 2, 3, 4] old

noncomputable def step (E G : List (List ℕ)) (a : ℕ) : List (List ℕ) :=
  β.rows fun q l => β.stepRow E G a q l (nth [] (sel a E G) (β.node q l))

noncomputable def iter (k : ℕ) : List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → Bool) → Bool :=
  @Nat.rec (fun _ => List (List ℕ) → List (List ℕ) → (List (List ℕ) → List (List ℕ) → Bool) → Bool) (fun E G c => c E G)
    (fun _ ih E G c => bif okM E && okM G then ih (β.step E G 0) (β.step E G 1) c else false) k

noncomputable def iterB (E : List (List ℕ)) (k : ℕ) : List ℕ → (List ℕ → Bool) → Bool :=
  @Nat.rec (fun _ => List ℕ → (List ℕ → Bool) → Bool) (fun B c => c B)
    (fun _ ih B c => bif ok B then ih (mulRow B B E) c else false) k

/-- the node `(0, 0)` -/
noncomputable def B₀ : List ℕ :=
  0 :: β.all :: (@List.rec ℕ (fun _ => List ℕ) [] (fun _ t _ => t) (@List.rec ℕ (fun _ => List ℕ) [] (fun _ t _ => t) β.z))

/-- `k` rounds for the relation, `kb` rounds for the nodes met on blanks, then the closure test for all lanes. -/
noncomputable def check (k kb : ℕ) : Bool :=
  β.iter k (β.init 0) (β.init 1) fun E G => iterB E kb β.B₀ fun B => Nat.beq (β.bad E G B) 0

end Batch

end RegLane


/-! Two fixed automata, one per half tape: a finite certificate is a set of classes (state, symbol, left class, right
class) closed under one step. All tables of a batch are checked together, one bit per table. Only `Pair.bad` is trusted. -/

namespace PairLane

open Turing Turing.BusyBeaver BeaverBound

/-- `n` lanes: lane `i` (bit `i` of every number) is one table. `N q a t`: next state is `t`; `W q a`: writes 1;
`V q a`: moves left. `f`, `g`: the two automata, digit `2 l + a`. -/
structure Pair where
  LS : List ℕ
  RS : List ℕ
  f : List ℕ
  g : List ℕ
  all : ℕ
  N : List (List (List ℕ))
  W : List (List ℕ)
  V : List (List ℕ)

noncomputable def nth {α : Type} (d : α) (l : List α) (i : ℕ) : α :=
  @List.rec α (fun _ => Nat → α) (fun _ => d) (fun x _ ih i => @Nat.rec (fun _ => α) x (fun j _ => ih j) i) l i
noncomputable def orL {α : Type} (l : List α) (f : α → Nat) : ℕ := @List.rec α (fun _ => Nat) 0 (fun x _ ih => Nat.lor (f x) ih) l
noncomputable def fold {α β : Type} (f : α → β → β) (l : List α) (b : β) : β :=
  @List.rec α (fun _ => β → β) (fun b => b) (fun x _ ih b => ih (f x b)) l b
noncomputable def mp {α β : Type} (f : α → β) (l : List α) : List β := @List.rec α (fun _ => List β) [] (fun x _ ih => f x :: ih) l
/-- `acc ||| (m &&& row)`, elementwise -/
noncomputable def orAnd (m : ℕ) (row : List ℕ) : List ℕ → List ℕ :=
  @List.rec Nat (fun _ => List ℕ → List ℕ) (fun acc => acc)
    (fun x _ ih acc => @List.rec Nat (fun _ => List ℕ) [] (fun y ys _ => Nat.lor y (Nat.land m x) :: ih ys) acc) row
noncomputable def lacks (m y : ℕ) : ℕ := Nat.xor m (Nat.land m y)
noncomputable def ok (l : List ℕ) : Bool := @List.rec Nat (fun _ => Bool) true (fun x _ ih => bif Nat.ble x x then ih else false) l
noncomputable def okM (l : List (List ℕ)) : Bool := @List.rec _ (fun _ => Bool) true (fun x _ ih => bif ok x then ih else false) l
noncomputable def okS (l : List (List (List ℕ))) : Bool := @List.rec _ (fun _ => Bool) true (fun x _ ih => bif okM x then ih else false) l

namespace Pair
variable (β : Pair)

noncomputable def nx (q a t : ℕ) : ℕ := nth 0 (nth [] (nth [] β.N q) a) t
noncomputable def wr (q a : ℕ) : ℕ := nth 0 (nth [] β.W q) a
noncomputable def lf (q a : ℕ) : ℕ := nth 0 (nth [] β.V q) a
/-- lanes whose entry `(q, a)` is: next state `t`, write `b`, move left (`d = 1`) or right (`d = 0`) -/
noncomputable def ins (q a t b d : ℕ) : ℕ :=
  Nat.land (Nat.land (β.nx q a t) (@Nat.rec (fun _ => Nat) (Nat.xor β.all (β.wr q a)) (fun _ _ => β.wr q a) b))
    (@Nat.rec (fun _ => Nat) (Nat.xor β.all (β.lf q a)) (fun _ _ => β.lf q a) d)
noncomputable def mis (q a : ℕ) : ℕ := Nat.xor β.all (orL [0, 1, 2, 3, 4] fun t => β.nx q a t)
noncomputable def fn (a l : ℕ) : ℕ := nth 0 β.f (Nat.add (Nat.mul 2 l) a)
noncomputable def gn (a r : ℕ) : ℕ := nth 0 β.g (Nat.add (Nat.mul 2 r) a)
noncomputable def row (S : List (List (List ℕ))) (q a l : ℕ) : List ℕ := nth [] (nth [] S (Nat.add (Nat.mul 2 q) a)) l
/-- all classes met by an instruction `(t, b, d)` with left class `l`, listed by right class -/
noncomputable def met (S : List (List (List ℕ))) (t b d l : ℕ) : List ℕ :=
  fold (fun q acc => fold (fun a acc => bif Nat.beq (β.ins q a t b d) 0 then acc else
    orAnd (β.ins q a t b d) (row S q a l) acc) [0, 1] acc) [0, 1, 2, 3, 4] (mp (fun _ => 0) β.RS)

noncomputable def step (S : List (List (List ℕ))) : List (List (List ℕ)) :=
  @List.rec Nat (fun _ => List (List (List ℕ))) [] (fun t _ ih => @List.rec Nat (fun _ => List (List (List ℕ))) ih (fun a _ ih2 =>
    mp (fun l => mp (fun r => Nat.lor (nth 0 (row S t a l) r) (orL [0, 1] fun b => Nat.lor
      (orL β.LS fun l₀ => bif Nat.beq (β.fn b l₀) l then nth 0 (β.met S t b 0 l₀) (β.gn a r) else 0)
      (orL β.RS fun r₀ => bif Nat.beq (β.gn b r₀) r then nth 0 (β.met S t b 1 (β.fn a l)) r₀ else 0))) β.RS) β.LS :: ih2) [0, 1]) [0, 1, 2, 3, 4]

noncomputable def iter (k : ℕ) : List (List (List ℕ)) → (List (List (List ℕ)) → Bool) → Bool :=
  @Nat.rec (fun _ => List (List (List ℕ)) → (List (List (List ℕ)) → Bool) → Bool) (fun S c => c S)
    (fun _ ih S c => bif okS S then ih (β.step S) c else false) k

noncomputable def init : List (List (List ℕ)) :=
  mp (fun i => mp (fun l => mp (fun r => bif Nat.beq (Nat.add i (Nat.add l r)) 0 then β.all else 0) β.RS) β.LS) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- lanes where `S` misses the start, is not closed, or meets a missing entry -/
noncomputable def bad (S : List (List (List ℕ))) : ℕ :=
  Nat.lor (lacks β.all (nth 0 (row S 0 0 0) 0)) (Nat.lor
    (orL [0, 1, 2, 3, 4] fun q => orL [0, 1] fun a => orL β.LS fun l => orL β.RS fun r =>
      Nat.land (β.mis q a) (nth 0 (row S q a l) r))
    (orL [0, 1, 2, 3, 4] fun t => orL [0, 1] fun b => orL [0, 1] fun a => orL β.LS fun l => orL β.RS fun r => Nat.lor
      (lacks (nth 0 (β.met S t b 0 l) (β.gn a r)) (nth 0 (row S t a (β.fn b l)) r))
      (lacks (nth 0 (β.met S t b 1 (β.fn a l)) r) (nth 0 (row S t a l) (β.gn b r)))))

noncomputable def check (k : ℕ) : Bool := β.iter k β.init fun S => Nat.beq (β.bad S) 0
end Pair

theorem nth_eq {α : Type} (d : α) (l : List α) (i : ℕ) : nth d l i = l.getD i d := by
  induction l generalizing i with
  | nil => simp [nth]
  | cons x l ih => cases i with
    | zero => simp [nth]
    | succ i => simpa [nth] using ih i

theorem orL_false {α : Type} {l : List α} {f : α → ℕ} {i : ℕ} (h : (orL l f).testBit i = false) :
    ∀ x ∈ l, (f x).testBit i = false := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h' : (f x ||| orL l f).testBit i = false := h
    rw [Nat.testBit_or, Bool.or_eq_false_iff] at h'
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h'.1
    · exact ih h'.2 y hy

theorem orL_true {α : Type} {l : List α} {f : α → ℕ} {i : ℕ} (h : (orL l f).testBit i = true) :
    ∃ x ∈ l, (f x).testBit i = true := by
  by_contra hn
  push Not at hn
  have : ∀ l' : List α, (∀ x ∈ l', x ∈ l) → (orL l' f).testBit i = false := by
    intro l'
    induction l' with
    | nil => intro _; exact Nat.zero_testBit i
    | cons x l' ih =>
      intro hx
      change (f x ||| orL l' f).testBit i = false
      rw [Nat.testBit_or, ih (fun y hy => hx y (List.mem_cons_of_mem _ hy)), Bool.or_false]
      simpa using hn x (hx x (by simp))
  rw [this l (fun _ hx => hx)] at h
  cases h

theorem orAnd_cons (m x y : ℕ) (row ys : List ℕ) :
    orAnd m (x :: row) (y :: ys) = (y ||| (m &&& x)) :: orAnd m row ys := rfl

theorem orAnd_length (m : ℕ) (row acc : List ℕ) : (orAnd m row acc).length = acc.length := by
  induction row generalizing acc with
  | nil => rfl
  | cons x row ih => cases acc with
    | nil => rfl
    | cons y ys => rw [orAnd_cons, List.length_cons, ih, List.length_cons]

theorem orAnd_left {m i u : ℕ} {row acc : List ℕ} (h : (acc.getD u 0).testBit i = true) :
    ((orAnd m row acc).getD u 0).testBit i = true := by
  induction row generalizing acc u with
  | nil => exact h
  | cons x row ih => cases acc with
    | nil => simp at h
    | cons y ys => cases u with
      | zero => rw [orAnd_cons]; simp only [List.getD_cons_zero] at h ⊢; rw [Nat.testBit_or, h, Bool.true_or]
      | succ u => rw [orAnd_cons]; simp only [List.getD_cons_succ] at h ⊢; exact ih h

theorem orAnd_right {m i u : ℕ} {row acc : List ℕ} (hu : u < acc.length) (hm : m.testBit i = true)
    (h : (row.getD u 0).testBit i = true) : ((orAnd m row acc).getD u 0).testBit i = true := by
  induction row generalizing acc u with
  | nil => simp at h
  | cons x row ih => cases acc with
    | nil => simp at hu
    | cons y ys => cases u with
      | zero =>
        rw [orAnd_cons]; simp only [List.getD_cons_zero] at h ⊢
        rw [Nat.testBit_or, Nat.testBit_and, hm, h, Bool.and_true, Bool.or_true]
      | succ u => rw [orAnd_cons]; simp only [List.getD_cons_succ] at h ⊢; exact ih (by simpa using hu) h

/-- What a step keeps, and what the step of one chosen element adds, holds after the whole fold. -/
theorem fold_ge {α β : Type} {f : α → β → β} {l : List α} {x₀ : α} (hx : x₀ ∈ l) (I P : β → Prop)
    (hI : ∀ x b, I b → I (f x b)) (hP : ∀ x b, P b → P (f x b)) (h : ∀ b, I b → P (f x₀ b)) (b : β) (hb : I b) :
    P (fold f l b) := by
  have keep : ∀ (l : List α) b, P b → P (fold f l b) := by
    intro l
    induction l with
    | nil => exact fun _ h => h
    | cons x l ih => exact fun b h => ih _ (hP x b h)
  induction l generalizing b with
  | nil => simp at hx
  | cons x l ih =>
    change P (fold f l (f x b))
    rcases List.mem_cons.mp hx with rfl | hx
    · exact keep l _ (h b hb)
    · exact ih hx _ (hI x b hb)

theorem fold_inv {α β : Type} {f : α → β → β} (l : List α) (I : β → Prop) (hI : ∀ x b, I b → I (f x b)) (b : β) (hb : I b) :
    I (fold f l b) := by
  induction l generalizing b with
  | nil => exact hb
  | cons x l ih => exact ih _ (hI x b hb)

theorem lacks_false {m y i : ℕ} (h : (lacks m y).testBit i = false) (hm : m.testBit i = true) :
    y.testBit i = true := by
  have h' : (m ^^^ (m &&& y)).testBit i = false := h
  rw [Nat.testBit_xor, Nat.testBit_and, hm, Bool.true_and] at h'
  simpa using h'

theorem mp_length {α β : Type} (f : α → β) (l : List α) : (mp f l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg Nat.succ ih

namespace Pair

/-- Lane `i` holds the table `tb`. -/
structure Holds (β : Pair) (i : ℕ) (tb : Program 5) : Prop where
  all : β.all.testBit i = true
  none : ∀ (q : Fin 5) (a : Fin 2), tb.get (q, a) = none → ∀ t < 5, (β.nx q.val a.val t).testBit i = false
  next : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m → (β.nx q.val a.val m.state.val).testBit i = true
  write : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m →
    (β.wr q.val a.val).testBit i = decide (m.write.val = 1)
  left : ∀ (q : Fin 5) (a : Fin 2) (m : Move 5), tb.get (q, a) = some m → (β.lf q.val a.val).testBit i = m.left

theorem ins_bit {β : Pair} {i : ℕ} {tb : Program 5} (h : β.Holds i tb) {q : Fin 5} {a : Fin 2} {m : Move 5}
    (hm : tb.get (q, a) = some m) :
    (β.ins q.val a.val m.state.val m.write.val (if m.left then 1 else 0)).testBit i = true := by
  have hw := h.write q a m hm
  have hl := h.left q a m hm
  have hn := h.next q a m hm
  have ha := h.all
  rcases m with ⟨t, b, left⟩
  have e1 : (@Nat.rec (fun _ => ℕ) (Nat.xor β.all (β.wr q.val a.val)) (fun _ _ => β.wr q.val a.val) b.val).testBit i = true := by
    fin_cases b
    · change (β.all ^^^ β.wr q.val a.val).testBit i = true
      rw [Nat.testBit_xor, ha, hw]; rfl
    · change (β.wr q.val a.val).testBit i = true
      rw [hw]; rfl
  have e2 : (@Nat.rec (fun _ => ℕ) (Nat.xor β.all (β.lf q.val a.val)) (fun _ _ => β.lf q.val a.val)
      (if left then 1 else 0)).testBit i = true := by
    cases left
    · change (β.all ^^^ β.lf q.val a.val).testBit i = true
      rw [Nat.testBit_xor, ha, hl]; rfl
    · exact hl
  change ((β.nx q.val a.val t.val &&& _) &&& _).testBit i = true
  rw [Nat.testBit_and, Nat.testBit_and, hn, e1, e2]; rfl

theorem met_ge (β : Pair) (S : List (List (List ℕ))) {i t b d l r : ℕ} (q : Fin 5) (a : Fin 2) (hr : r < β.RS.length)
    (hi : (β.ins q.val a.val t b d).testBit i = true) (hS : ((row S q.val a.val l).getD r 0).testBit i = true) :
    ((β.met S t b d l).getD r 0).testBit i = true := by
  have st : ∀ q : Fin 5, q.val ∈ [0, 1, 2, 3, 4] := by decide
  have sy : ∀ a : Fin 2, a.val ∈ [0, 1] := by decide
  have hne : Nat.beq (β.ins q.val a.val t b d) 0 = false := by
    cases hb : Nat.beq (β.ins q.val a.val t b d) 0 with
    | false => rfl
    | true => rw [Nat.eq_of_beq_eq_true hb, Nat.zero_testBit] at hi; cases hi
  have len : ∀ q a (acc : List ℕ), acc.length = β.RS.length →
      (bif Nat.beq (β.ins q a t b d) 0 then acc else orAnd (β.ins q a t b d) (row S q a l) acc).length = β.RS.length := by
    intro q a acc h
    cases Nat.beq (β.ins q a t b d) 0
    · exact (orAnd_length _ _ _).trans h
    · exact h
  have keep : ∀ q a (acc : List ℕ), (acc.getD r 0).testBit i = true →
      ((bif Nat.beq (β.ins q a t b d) 0 then acc else orAnd (β.ins q a t b d) (row S q a l) acc).getD r 0).testBit i = true := by
    intro q a acc h
    cases Nat.beq (β.ins q a t b d) 0
    · exact orAnd_left h
    · exact h
  refine fold_ge (st q) (fun acc => acc.length = β.RS.length) (fun acc => (acc.getD r 0).testBit i = true)
    (fun q acc h => fold_inv _ (fun acc => acc.length = β.RS.length) (fun a acc h => len q a acc h) acc h)
    (fun q acc h => fold_inv _ (fun acc => (acc.getD r 0).testBit i = true) (fun a acc h => keep q a acc h) acc h)
    (fun acc h => ?_) _ (mp_length _ _)
  refine fold_ge (sy a) (fun acc => acc.length = β.RS.length) (fun acc => (acc.getD r 0).testBit i = true)
    (fun a acc h => len _ a acc h) (fun a acc h => keep _ a acc h) (fun acc h => ?_) acc h
  change ((bif Nat.beq (β.ins q.val a.val t b d) 0 then acc else orAnd (β.ins q.val a.val t b d) (row S q.val a.val l) acc).getD r 0).testBit i = true
  rw [hne]
  exact orAnd_right (by rw [h]; exact hr) hi hS

/-- Lanes that are not in `bad` hold a table with a finite certificate. -/
theorem sound (β : Pair) {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (hLS : ∀ l < A, l ∈ β.LS) (hRS : ∀ r < B, r ∈ β.RS)
    (hlen : β.RS.length = B) (hf : ∀ a < 2, ∀ l < A, β.fn a l < A) (hg : ∀ a < 2, ∀ r < B, β.gn a r < B)
    (hf₀ : β.fn 0 0 = 0) (hg₀ : β.gn 0 0 = 0) (S : List (List (List ℕ))) {i : ℕ}
    (hbad : (β.bad S).testBit i = false) {tb : Program 5} (h : β.Holds i tb) : TabReg tb := by
  have or2 : ∀ {x y : ℕ}, (Nat.lor x y).testBit i = false → x.testBit i = false ∧ y.testBit i = false := by
    intro x y hxy
    have h' : (x ||| y).testBit i = false := hxy
    rwa [Nat.testBit_or, Bool.or_eq_false_iff] at h'
  have st : ∀ q : Fin 5, q.val ∈ [0, 1, 2, 3, 4] := by decide
  have sy : ∀ a : Fin 2, a.val ∈ [0, 1] := by decide
  unfold bad at hbad
  obtain ⟨h1, hbad⟩ := or2 hbad
  obtain ⟨h2, h3⟩ := or2 hbad
  refine ⟨Fin A, Fin B, inferInstance, inferInstance, ⟨0, hA⟩, ⟨0, hB⟩, fun a l => ⟨β.fn a.val l.val, hf _ a.isLt _ l.isLt⟩,
    fun a r => ⟨β.gn a.val r.val, hg _ a.isLt _ r.isLt⟩,
    fun q a l r => ((row S q.val a.val l.val).getD r.val 0).testBit i = true,
    Fin.ext hf₀, Fin.ext hg₀, ?_, ?_⟩
  · have := lacks_false h1 h.all
    rwa [nth_eq] at this
  intro q a l r hS
  cases hget : tb.get (q, a) with
  | none =>
    exfalso
    have h4 := orL_false (orL_false (orL_false (orL_false h2 _ (st q)) _ (sy a)) _ (hLS _ l.isLt)) _ (hRS _ r.isLt)
    have hmis : (β.mis q.val a.val).testBit i = true := by
      change (β.all ^^^ orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i = true
      rw [Nat.testBit_xor, h.all]
      cases ho : (orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i with
      | false => rfl
      | true =>
        obtain ⟨t, ht, hb⟩ := orL_true ho
        have ht5 : t < 5 := by simp at ht; omega
        rw [h.none q a hget t ht5] at hb
        cases hb
    have h5 : (β.mis q.val a.val &&& nth 0 (row S q.val a.val l.val) r.val).testBit i = false := h4
    rw [Nat.testBit_and, hmis, nth_eq, hS] at h5
    cases h5
  | some m =>
    refine ⟨m, rfl, ?_⟩
    have hins := ins_bit h hget
    have cell := fun (a' : Fin 2) (l' : Fin A) (r' : Fin B) => or2 (orL_false (orL_false (orL_false (orL_false
      (orL_false h3 _ (st m.state)) _ (sy m.write)) _ (sy a')) _ (hLS _ l'.isLt)) _ (hRS _ r'.isLt))
    cases hdir : m.left with
    | false =>
      refine Or.inl ⟨rfl, fun a' r' hr' => ?_⟩
      rw [hdir] at hins
      have hr₂ : β.gn a'.val r'.val = r.val := congrArg Fin.val hr'
      have h4 := (cell a' l r').1
      rw [hr₂, nth_eq, nth_eq] at h4
      exact lacks_false h4 (β.met_ge S q a (by rw [hlen]; exact r.isLt) hins hS)
    | true =>
      refine Or.inr ⟨rfl, fun a' l' hl' => ?_⟩
      rw [hdir] at hins
      have hl₂ : β.fn a'.val l'.val = l.val := congrArg Fin.val hl'
      have h4 := (cell a' l' r).2
      rw [hl₂, nth_eq, nth_eq] at h4
      exact lacks_false h4 (β.met_ge S q a (by rw [hlen]; exact r.isLt) hins hS)

end Pair

end PairLane


/-! Hints for `RegLane.lane_sound`, computed while the file is read; the kernel only does the closure test. Nothing here needs a proof. -/

namespace RegLane.Hint

/-- `d`: digits of the automaton. `nx q a t`, `w q a`, `v q a`: lanes by next state, written 1, left move. -/
structure Src where
  D : ℕ
  d : Array ℕ
  all : ℕ
  nx : Array (Array (Array ℕ))
  w : Array (Array ℕ)
  v : Array (Array ℕ)

def Src.ins (s : Src) (left : Bool) (q a t b : ℕ) : ℕ :=
  ((s.nx.getD q #[]).getD a #[]).getD t 0 &&& (if b = 1 then (s.w.getD q #[]).getD a 0 else s.all ^^^ (s.w.getD q #[]).getD a 0) &&& (if left then (s.v.getD q #[]).getD a 0 else s.all ^^^ (s.v.getD q #[]).getD a 0)
def Src.mis (s : Src) : List (List ℕ) :=
  (List.range 5).map fun q => (List.range 2).map fun a => s.all ^^^ ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0
def Src.tab (s : Src) (left : Bool) : List (List (List (List ℕ))) :=
  (List.range 5).map fun q => (List.range 2).map fun a => (List.range 5).map fun t => (List.range 2).map fun b => s.ins left q a t b
def Src.F (s : Src) : List (List (List ℕ)) :=
  (List.range 2).map fun a => (List.range s.D).map fun l => (List.range s.D).map fun l' => if s.d[2*l+a]! = l' then s.all else 0

/-- Least closed relation: rows by symbol and node, updated in place. -/
def Src.close (s : Src) : List (List ℕ) × List (List ℕ) × List ℕ := Id.run do
  let D := s.D
  let N := 5*D+1
  let nd := fun (q l : ℕ) => 1 + q*D + l
  let zero : Array ℕ := Array.replicate N 0
  let mut M : Array (Array ℕ) := Array.replicate (2*N) zero   -- row a*N+p
  let mut mv : Array (ℕ × ℕ × ℕ × ℕ × ℕ) := #[]
  for a in [0:2] do
    M := M.set! (a*N) (zero.set! 0 s.all)
    for q in [0:5] do
      let ms := s.all ^^^ ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0
      for l in [0:D] do M := M.set! (a*N + nd q l) (zero.set! 0 ms)
      for t in [0:5] do
        for b in [0:2] do
          let r := s.ins false q a t b
          if r ≠ 0 then
            for l in [0:D] do
              let k := a*N + nd q l
              M := M.modify k fun row => row.modify (nd t s.d[2*l+b]!) (· ||| r)
          let m := s.ins true q a t b
          if m ≠ 0 then mv := mv.push (q, a, t, b, m)
  let mut go := true
  while go do
    go := false
    for l1 in [0:D] do
      for a1 in [0:2] do
        let l := s.d[2*l1+a1]!
        for (q, a, t, b, m) in mv do
          let k := a*N + nd q l
          let r := M[a1*N + nd t l1]!
          let mut tgt := M[k]!
          let mut ch := false
          for h : i in [0:N] do
            let x := r[i]! &&& m
            if x ≠ 0 then
              let rb := M[b*N + i]!
              for u in [0:N] do
                let y := x &&& rb[u]!
                if y ≠ 0 then
                  let old := tgt[u]!
                  let new := old ||| y
                  if new ≠ old then
                    tgt := tgt.set! u new
                    ch := true
          if ch then
            M := M.set! k tgt
            go := true
  let mut B := zero.set! 1 s.all
  let mut g2 := true
  while g2 do
    g2 := false
    for p in [0:N] do
      if B[p]! ≠ 0 then
        for u in [0:N] do
          let new := B[u]! ||| (B[p]! &&& (M.getD p #[]).getD u 0)
          if new ≠ B[u]! then
            B := B.set! u new
            g2 := true
  let rows := M.map Array.toList
  return ((rows.extract 0 N).toList, (rows.extract N (2*N)).toList, B.toList)

end RegLane.Hint


/-! Hints for `PairLane.Pair.sound`, computed while the file is read. Nothing here needs a proof. -/

namespace PairLane.Hint
open RegLane.Hint

end PairLane.Hint


/-! The matrix certificate of `RegLane` with packed rows: `P a p` is one number with `5 D + 1` fields of `n` bits; field `u`
holds the lanes whose relation has the edge from node `p` to node `u` on symbol `a`. One left automaton `f` for all lanes. -/

namespace FarPack

open BeaverBound PairLane

/-- `1 + 2^n + ... `, `w` terms -/
noncomputable def rep (n w : ℕ) : ℕ := @Nat.rec (fun _ => ℕ) 0 (fun _ ih => Nat.add (Nat.mul (Nat.pow 2 n) ih) 1) w

theorem rep_bit {n i y : ℕ} (hi : i < n) (hy : y < 2 ^ n) (hb : y.testBit i = true) :
    ∀ w u, u < w → (y * rep n w).testBit (u * n + i) = true := by
  intro w
  induction w with
  | zero => intro u hu; omega
  | succ w ih =>
    intro u hu
    have e : y * rep n (w + 1) = 2 ^ n * (y * rep n w) + y := by
      change y * (2 ^ n * rep n w + 1) = _
      ring
    rw [e, Nat.testBit_two_pow_mul_add _ hy]
    cases u with
    | zero => rw [if_pos (by omega)]; simpa using hb
    | succ u =>
      have h1 : (u + 1) * n + i = u * n + i + n := by ring
      rw [if_neg (by omega), h1, Nat.add_sub_cancel]
      exact ih u (by omega)

structure Far where
  n : ℕ
  D : ℕ
  W : ℕ
  Rep : ℕ
  /-- node numbers `0 .. 5 D` -/
  NS : List ℕ
  P : List (List ℕ)
  B : ℕ

variable (β : Pair) (φ : Far)

noncomputable def Far.row (a p : ℕ) : ℕ := nth 0 (nth [] φ.P a) p
noncomputable def Far.node (q l : ℕ) : ℕ := Nat.succ (Nat.add (Nat.mul q φ.D) l)
/-- field `s` of `x`, copied to all fields -/
noncomputable def Far.spread (x s : ℕ) : ℕ := Nat.mul (Nat.land β.all (Nat.shiftRight x (Nat.mul s φ.n))) φ.Rep
/-- read `a₁` in state `(t, l₁)`, then `b` -/
noncomputable def Far.two (t l₁ a₁ b : ℕ) : ℕ :=
  orL φ.NS fun s => Nat.land (φ.spread β (φ.row a₁ (φ.node t l₁)) s) (φ.row b s)

noncomputable def Far.bad : ℕ :=
  Nat.lor (Nat.land β.all φ.B) (Nat.lor (lacks (Nat.shiftLeft β.all φ.n) φ.B)
  (Nat.lor (orL φ.NS fun p => lacks (Nat.land (φ.spread β φ.B p) (φ.row 0 p)) φ.B)
  (orL [0, 1] fun a => Nat.lor (lacks β.all (φ.row a 0))
    (orL [0, 1, 2, 3, 4] fun q => Nat.lor (orL β.LS fun l => lacks (β.mis q a) (φ.row a (φ.node q l)))
      (orL [0, 1, 2, 3, 4] fun t => orL [0, 1] fun b => Nat.lor
        (bif Nat.beq (β.ins q a t b 0) 0 then 0 else
          orL β.LS fun l => lacks (Nat.shiftLeft (β.ins q a t b 0) (Nat.mul (φ.node t (β.fn b l)) φ.n)) (φ.row a (φ.node q l)))
        (bif Nat.beq (β.ins q a t b 1) 0 then 0 else orL β.LS fun l₁ => orL [0, 1] fun a₁ =>
          lacks (Nat.land (Nat.mul (Nat.land β.all (β.ins q a t b 1)) φ.Rep) (φ.two β t l₁ a₁ b)) (φ.row a (φ.node q (β.fn a₁ l₁)))))))))

theorem orL_zero {α : Type} {l : List α} {f : α → ℕ} (h : orL l f = 0) : ∀ x ∈ l, f x = 0 := by
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.zero_testBit]
  exact orL_false (by rw [h, Nat.zero_testBit]) x hx

theorem orL_ge {α : Type} {l : List α} {f : α → ℕ} {j : ℕ} {x : α} (hx : x ∈ l) (h : (f x).testBit j = true) :
    (orL l f).testBit j = true := by
  cases ho : (orL l f).testBit j with
  | true => rfl
  | false => rw [orL_false ho x hx] at h; cases h

theorem lacks_zero {m y j : ℕ} (h : lacks m y = 0) (hm : m.testBit j = true) : y.testBit j = true :=
  lacks_false (by rw [h, Nat.zero_testBit]) hm

theorem or_zero {x y : ℕ} (h : Nat.lor x y = 0) : x = 0 ∧ y = 0 := Nat.or_eq_zero_iff.mp h

theorem skip_zero {x y : ℕ} {i : ℕ} (hx : x.testBit i = true) (h : (bif Nat.beq x 0 then 0 else y) = 0) : y = 0 := by
  cases hb : Nat.beq x 0 with
  | true => rw [Nat.eq_of_beq_eq_true hb, Nat.zero_testBit] at hx; cases hx
  | false => rw [hb] at h; exact h

theorem shiftLeft_bit {x k i : ℕ} (h : x.testBit i = true) : (Nat.shiftLeft x k).testBit (k + i) = true := by
  change (x <<< k).testBit (k + i) = true
  rw [Nat.testBit_shiftLeft, Nat.add_sub_cancel_left, h]
  simp

theorem sound (hD : 0 < φ.D) (hW : φ.W = 5 * φ.D + 1) (hRep : φ.Rep = rep φ.n φ.W) (hall : β.all < 2 ^ φ.n)
    (hNS : ∀ s < φ.W, s ∈ φ.NS) (hLS : ∀ l < φ.D, l ∈ β.LS) (hf : ∀ a < 2, ∀ l < φ.D, β.fn a l < φ.D) (hf₀ : β.fn 0 0 = 0)
    (hbad : φ.bad β = 0) {i : ℕ} (hi : i < φ.n) {tb : Program 5} (h : β.Holds i tb) : TabReg tb := by
  have st : ∀ q : Fin 5, q.val ∈ [0, 1, 2, 3, 4] := by decide
  have sy : ∀ a : Fin 2, a.val ∈ [0, 1] := by decide
  let idx : Option (Fin 5 × Fin φ.D) → ℕ := fun p => match p with
    | none => 0
    | some (q, l) => φ.node q.val l.val
  have idx_lt : ∀ p, idx p < φ.W := by
    intro p
    rw [hW]
    rcases p with _ | ⟨q, l⟩
    · exact Nat.succ_pos _
    · change (q.val * φ.D + l.val) + 1 < 5 * φ.D + 1
      have h1 : (q.val + 1) * φ.D ≤ 5 * φ.D := Nat.mul_le_mul_right _ q.isLt
      have h2 := l.isLt
      rw [Nat.add_mul, one_mul] at h1
      omega
  have spread_bit : ∀ (x s u : ℕ), u < φ.W → x.testBit (s * φ.n + i) = true →
      (φ.spread β x s).testBit (u * φ.n + i) = true := by
    intro x s u hu hx
    change (((β.all &&& (x >>> (s * φ.n))) * φ.Rep)).testBit _ = true
    rw [hRep]
    refine rep_bit hi (lt_of_le_of_lt Nat.and_le_left hall) ?_ _ _ hu
    rw [Nat.testBit_and, h.all, Nat.testBit_shiftRight, hx]; rfl
  have and2 : ∀ {x y j : ℕ}, x.testBit j = true → y.testBit j = true → (Nat.land x y).testBit j = true := by
    intro x y j hx hy
    change (x &&& y).testBit j = true
    rw [Nat.testBit_and, hx, hy]; rfl
  unfold Far.bad at hbad
  obtain ⟨h1, hbad⟩ := or_zero hbad
  obtain ⟨h2, hbad⟩ := or_zero hbad
  obtain ⟨h3, hbad⟩ := or_zero hbad
  have hsym := fun a : Fin 2 => or_zero (orL_zero hbad a.val (sy a))
  have hst := fun (a : Fin 2) (q : Fin 5) => or_zero (orL_zero (hsym a).2 q.val (st q))
  have hmove := fun (a : Fin 2) (q t : Fin 5) (b : Fin 2) =>
    or_zero (orL_zero (orL_zero (hst a q).2 t.val (st t)) b.val (sy b))
  let edge : Option (Fin 5 × Fin φ.D) → Fin 2 → Option (Fin 5 × Fin φ.D) → Prop := fun p a q =>
    match p with
    | none => q = none
    | some _ => (φ.row a.val (idx p)).testBit (idx q * φ.n + i) = true
  have row : ∀ (p : Option (Fin 5 × Fin φ.D)) (a : Fin 2) (q), edge p a q →
      (φ.row a.val (idx p)).testBit (idx q * φ.n + i) = true := by
    intro p a q hpq
    cases p with
    | some p => exact hpq
    | none =>
      obtain rfl : q = none := hpq
      have := lacks_zero (hsym a).1 h.all
      simpa [idx] using this
  refine RegLane.tabReg_of_rel tb (fun a l => ⟨β.fn a.val l.val, hf _ a.isLt _ l.isLt⟩) ⟨0, hD⟩ (Fin.ext hf₀) edge
    (fun p => φ.B.testBit (idx p * φ.n + i) = true) (fun a q => Iff.rfl) ?_ ?_ ?_ ?_ ?_ ?_
  · have h4 := lacks_zero h2 (shiftLeft_bit (k := φ.n) h.all)
    have e : idx (some (0, ⟨0, hD⟩)) = 1 := by change (0 * φ.D + 0) + 1 = 1; omega
    rw [e, one_mul]
    exact h4
  · intro hb
    have hb' : φ.B.testBit i = true := by simpa [idx] using hb
    have h4 := and2 h.all hb'
    rw [h1, Nat.zero_testBit] at h4
    cases h4
  · intro p q hp hpq
    exact lacks_zero (orL_zero h3 (idx p) (hNS _ (idx_lt p))) (and2 (spread_bit _ _ _ (idx_lt q) hp) (row p 0 q hpq))
  · intro q a l hget
    have h4 := orL_zero (hst a q).1 l.val (hLS _ l.isLt)
    have hmis : (β.mis q.val a.val).testBit i = true := by
      change (β.all ^^^ orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i = true
      rw [Nat.testBit_xor, h.all]
      cases ho : (orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i with
      | false => rfl
      | true =>
        obtain ⟨t, ht, hb⟩ := orL_true ho
        have ht5 : t < 5 := by simp at ht; omega
        rw [h.none q a hget t ht5] at hb
        cases hb
    have h5 := lacks_zero h4 hmis
    change (φ.row a.val (φ.node q.val l.val)).testBit (0 * φ.n + i) = true
    simpa using h5
  · intro q a l m hget hdir
    have hins := Pair.ins_bit h hget
    rw [hdir] at hins
    have h4 := orL_zero (skip_zero hins (hmove a q m.state m.write).1) l.val (hLS _ l.isLt)
    exact lacks_zero h4 (shiftLeft_bit hins)
  · intro q a m hget hdir l' a' s t hs ht
    have hins := Pair.ins_bit h hget
    rw [hdir] at hins
    have h4 := orL_zero (orL_zero (skip_zero hins (hmove a q m.state m.write).2) l'.val (hLS _ l'.isLt)) a'.val (sy a')
    refine lacks_zero h4 (and2 ?_ (orL_ge (hNS _ (idx_lt s)) (and2 (spread_bit _ _ _ (idx_lt t) (row (some (m.state, l')) a' s hs)) (row s m.write t ht))))
    change ((β.all &&& β.ins q.val a.val m.state.val m.write.val 1) * φ.Rep).testBit _ = true
    rw [hRep]
    refine rep_bit hi (lt_of_le_of_lt Nat.and_le_left hall) ?_ _ _ (idx_lt t)
    exact and2 h.all hins

/-- Untrusted: the packed relation from the hint builder. -/
def packRow (n : ℕ) (l : List ℕ) : ℕ := l.foldr (fun x acc => (acc <<< n) ||| x) 0
def hint (s : RegLane.Hint.Src) (n : ℕ) : List (List ℕ) × ℕ :=
  let r := s.close
  ([r.1.map (packRow n), r.2.1.map (packRow n)], packRow n r.2.2)

end FarPack


/-! The packed matrix check with an automaton per table: `F a l l'` holds the lanes whose left automaton goes from `l` to
`l'` on `a`. For automata that serve only a few tables. -/

namespace FarMix

open BeaverBound PairLane FarPack

variable (β : Pair) (φ : Far) (F : List (List (List ℕ)))

noncomputable def fm (a l l' : ℕ) : ℕ := nth 0 (nth [] (nth [] F a) l) l'

noncomputable def bad : ℕ :=
  Nat.lor (Nat.land β.all φ.B) (Nat.lor (lacks (Nat.shiftLeft β.all φ.n) φ.B)
  (Nat.lor (orL φ.NS fun p => lacks (Nat.land (φ.spread β φ.B p) (φ.row 0 p)) φ.B)
  (Nat.lor (lacks β.all (fm F 0 0 0))
  (Nat.lor (orL [0, 1] fun a => orL β.LS fun l => lacks β.all (orL β.LS fun l' => fm F a l l'))
  (orL [0, 1] fun a => Nat.lor (lacks β.all (φ.row a 0))
    (orL [0, 1, 2, 3, 4] fun q => Nat.lor (orL β.LS fun l => lacks (β.mis q a) (φ.row a (φ.node q l)))
      (orL [0, 1, 2, 3, 4] fun t => orL [0, 1] fun b => Nat.lor
        (bif Nat.beq (β.ins q a t b 0) 0 then 0 else orL β.LS fun l => orL β.LS fun l₂ =>
          bif Nat.beq (Nat.land (β.ins q a t b 0) (fm F b l l₂)) 0 then 0 else
            lacks (Nat.shiftLeft (Nat.land (β.ins q a t b 0) (fm F b l l₂)) (Nat.mul (φ.node t l₂) φ.n)) (φ.row a (φ.node q l)))
        (bif Nat.beq (β.ins q a t b 1) 0 then 0 else orL β.LS fun l₁ => orL [0, 1] fun a₁ => orL β.LS fun l =>
          bif Nat.beq (Nat.land (β.ins q a t b 1) (fm F a₁ l₁ l)) 0 then 0 else
            lacks (Nat.land (Nat.mul (Nat.land β.all (Nat.land (β.ins q a t b 1) (fm F a₁ l₁ l))) φ.Rep) (φ.two β t l₁ a₁ b))
              (φ.row a (φ.node q l))))))))))

theorem sound (hD : 0 < φ.D) (hW : φ.W = 5 * φ.D + 1) (hRep : φ.Rep = rep φ.n φ.W) (hall : β.all < 2 ^ φ.n)
    (hNS : ∀ s < φ.W, s ∈ φ.NS) (hLS : ∀ l < φ.D, l ∈ β.LS) (hLS' : ∀ l ∈ β.LS, l < φ.D)
    (hbad : bad β φ F = 0) {i : ℕ} (hi : i < φ.n) {tb : Program 5} (h : β.Holds i tb) : TabReg tb := by
  have st : ∀ q : Fin 5, q.val ∈ [0, 1, 2, 3, 4] := by decide
  have sy : ∀ a : Fin 2, a.val ∈ [0, 1] := by decide
  let idx : Option (Fin 5 × Fin φ.D) → ℕ := fun p => match p with
    | none => 0
    | some (q, l) => φ.node q.val l.val
  have idx_lt : ∀ p, idx p < φ.W := by
    intro p
    rw [hW]
    rcases p with _ | ⟨q, l⟩
    · exact Nat.succ_pos _
    · change (q.val * φ.D + l.val) + 1 < 5 * φ.D + 1
      have h1 : (q.val + 1) * φ.D ≤ 5 * φ.D := Nat.mul_le_mul_right _ q.isLt
      have h2 := l.isLt
      rw [Nat.add_mul, one_mul] at h1
      omega
  have spread_bit : ∀ (x s u : ℕ), u < φ.W → x.testBit (s * φ.n + i) = true →
      (φ.spread β x s).testBit (u * φ.n + i) = true := by
    intro x s u hu hx
    change (((β.all &&& (x >>> (s * φ.n))) * φ.Rep)).testBit _ = true
    rw [hRep]
    refine rep_bit hi (lt_of_le_of_lt Nat.and_le_left hall) ?_ _ _ hu
    rw [Nat.testBit_and, h.all, Nat.testBit_shiftRight, hx]; rfl
  have and2 : ∀ {x y j : ℕ}, x.testBit j = true → y.testBit j = true → (Nat.land x y).testBit j = true := by
    intro x y j hx hy
    change (x &&& y).testBit j = true
    rw [Nat.testBit_and, hx, hy]; rfl
  unfold bad at hbad
  obtain ⟨h1, hbad⟩ := or_zero hbad
  obtain ⟨h2, hbad⟩ := or_zero hbad
  obtain ⟨h3, hbad⟩ := or_zero hbad
  obtain ⟨h0, hbad⟩ := or_zero hbad
  obtain ⟨hF, hbad⟩ := or_zero hbad
  have ex : ∀ (a : Fin 2) (l : Fin φ.D), ∃ l' : Fin φ.D, (fm F a.val l.val l'.val).testBit i = true ∧
      (a = 0 ∧ l = ⟨0, hD⟩ → l' = ⟨0, hD⟩) := by
    intro a l
    by_cases h' : a = 0 ∧ l = ⟨0, hD⟩
    · exact ⟨⟨0, hD⟩, by rw [h'.1, h'.2]; exact lacks_zero h0 h.all, fun _ => rfl⟩
    · obtain ⟨l', hl', hb⟩ := orL_true (lacks_zero (orL_zero (orL_zero hF a.val (sy a)) l.val (hLS _ l.isLt)) h.all)
      exact ⟨⟨l', hLS' _ hl'⟩, hb, fun h'' => absurd h'' h'⟩
  choose next hnext hnext₀ using ex
  have hsym := fun a : Fin 2 => or_zero (orL_zero hbad a.val (sy a))
  have hst := fun (a : Fin 2) (q : Fin 5) => or_zero (orL_zero (hsym a).2 q.val (st q))
  have hmove := fun (a : Fin 2) (q t : Fin 5) (b : Fin 2) =>
    or_zero (orL_zero (orL_zero (hst a q).2 t.val (st t)) b.val (sy b))
  let edge : Option (Fin 5 × Fin φ.D) → Fin 2 → Option (Fin 5 × Fin φ.D) → Prop := fun p a q =>
    match p with
    | none => q = none
    | some _ => (φ.row a.val (idx p)).testBit (idx q * φ.n + i) = true
  have row : ∀ (p : Option (Fin 5 × Fin φ.D)) (a : Fin 2) (q), edge p a q →
      (φ.row a.val (idx p)).testBit (idx q * φ.n + i) = true := by
    intro p a q hpq
    cases p with
    | some p => exact hpq
    | none =>
      obtain rfl : q = none := hpq
      have := lacks_zero (hsym a).1 h.all
      simpa [idx] using this
  refine RegLane.tabReg_of_rel tb next ⟨0, hD⟩ (hnext₀ 0 _ ⟨rfl, rfl⟩) edge
    (fun p => φ.B.testBit (idx p * φ.n + i) = true) (fun a q => Iff.rfl) ?_ ?_ ?_ ?_ ?_ ?_
  · have h4 := lacks_zero h2 (shiftLeft_bit (k := φ.n) h.all)
    have e : idx (some (0, ⟨0, hD⟩)) = 1 := by change (0 * φ.D + 0) + 1 = 1; omega
    rw [e, one_mul]
    exact h4
  · intro hb
    have hb' : φ.B.testBit i = true := by simpa [idx] using hb
    have h4 := and2 h.all hb'
    rw [h1, Nat.zero_testBit] at h4
    cases h4
  · intro p q hp hpq
    exact lacks_zero (orL_zero h3 (idx p) (hNS _ (idx_lt p))) (and2 (spread_bit _ _ _ (idx_lt q) hp) (row p 0 q hpq))
  · intro q a l hget
    have h4 := orL_zero (hst a q).1 l.val (hLS _ l.isLt)
    have hmis : (β.mis q.val a.val).testBit i = true := by
      change (β.all ^^^ orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i = true
      rw [Nat.testBit_xor, h.all]
      cases ho : (orL [0, 1, 2, 3, 4] fun t => β.nx q.val a.val t).testBit i with
      | false => rfl
      | true =>
        obtain ⟨t, ht, hb⟩ := orL_true ho
        have ht5 : t < 5 := by simp at ht; omega
        rw [h.none q a hget t ht5] at hb
        cases hb
    have h5 := lacks_zero h4 hmis
    change (φ.row a.val (φ.node q.val l.val)).testBit (0 * φ.n + i) = true
    simpa using h5
  · intro q a l m hget hdir
    have hins := Pair.ins_bit h hget
    rw [hdir] at hins
    have h4 := orL_zero (orL_zero (skip_zero hins (hmove a q m.state m.write).1) l.val (hLS _ l.isLt))
      (next m.write l).val (hLS _ (next m.write l).isLt)
    have h5 := and2 hins (hnext m.write l)
    exact lacks_zero (skip_zero h5 h4) (shiftLeft_bit h5)
  · intro q a m hget hdir l' a' s t hs ht
    have hins := Pair.ins_bit h hget
    rw [hdir] at hins
    have h4 := orL_zero (orL_zero (orL_zero (skip_zero hins (hmove a q m.state m.write).2) l'.val (hLS _ l'.isLt)) a'.val (sy a'))
      (next a' l').val (hLS _ (next a' l').isLt)
    have h5 := and2 hins (hnext a' l')
    refine lacks_zero (skip_zero h5 h4) (and2 ?_ (orL_ge (hNS _ (idx_lt s)) (and2 (spread_bit _ _ _ (idx_lt t) (row (some (m.state, l')) a' s hs)) (row s m.write t ht))))
    change ((β.all &&& _) * φ.Rep).testBit _ = true
    rw [hRep]
    refine rep_bit hi (lt_of_le_of_lt Nat.and_le_left hall) ?_ _ _ (idx_lt t)
    exact and2 h.all h5


/-- Untrusted: masks of the automata, digits `2 l + a` per lane; lanes without a table get the first automaton. -/
def masks (D lanes : ℕ) (at' : ℕ → ℕ) (lib : Array (Array ℕ)) (n : ℕ) (pick : Array ℕ) : List (List (List ℕ)) := Id.run do
  let mut out : Array ℕ := Array.replicate (2*D*D) 0
  let mut used := 0
  for i in [0:n] do
    let d := lib.getD (pick.getD i 0) #[]
    let bit := 1 <<< at' i
    used := used ||| bit
    for l in [0:D] do
      for a in [0:2] do
        out := out.modify ((a*D + l)*D + d.getD (2*l + a) l) (· ||| bit)
  let _ := lanes
  return (List.range 2).map fun a => (List.range D).map fun l => (List.range D).map fun l' => out.getD ((a*D + l)*D + l') 0

/-- Untrusted: least closed relation with an automaton per lane. -/
def close (s : RegLane.Hint.Src) (F : Array (Array (Array ℕ))) : List (List ℕ) × List (List ℕ) × List ℕ := Id.run do
  let D := s.D
  let N := 5*D+1
  let nd := fun (q l : ℕ) => 1 + q*D + l
  let f := fun (a l l' : ℕ) => ((F.getD a #[]).getD l #[]).getD l' 0
  let zero : Array ℕ := Array.replicate N 0
  let mut M : Array (Array ℕ) := Array.replicate (2*N) zero
  let mut mv : Array (ℕ × ℕ × ℕ × ℕ × ℕ) := #[]
  for a in [0:2] do
    M := M.set! (a*N) (zero.set! 0 s.all)
    for q in [0:5] do
      let ms := s.all ^^^ ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0
      for l in [0:D] do M := M.set! (a*N + nd q l) (zero.set! 0 ms)
      for t in [0:5] do
        for b in [0:2] do
          let r := s.ins false q a t b
          if r ≠ 0 then
            for l in [0:D] do
              for l2 in [0:D] do
                let x := r &&& f b l l2
                if x ≠ 0 then M := M.modify (a*N + nd q l) fun row => row.modify (nd t l2) (· ||| x)
          let m := s.ins true q a t b
          if m ≠ 0 then mv := mv.push (q, a, t, b, m)
  let mut go := true
  while go do
    go := false
    for l1 in [0:D] do
      for a1 in [0:2] do
        for (q, a, t, b, m) in mv do
          let r := M[a1*N + nd t l1]!
          -- product of the row with the matrix, restricted to the lanes of this move
          let mut prod := zero
          for i in [0:N] do
            let x := r[i]! &&& m
            if x ≠ 0 then
              let rb := M[b*N + i]!
              for u in [0:N] do
                let y := x &&& rb[u]!
                if y ≠ 0 then prod := prod.modify u (· ||| y)
          for l in [0:D] do
            let k := m &&& f a1 l1 l
            if k ≠ 0 then
              let mut tgt := M[a*N + nd q l]!
              let mut ch := false
              for u in [0:N] do
                let y := k &&& prod[u]!
                if y ≠ 0 then
                  let old := tgt[u]!
                  if old ||| y ≠ old then
                    tgt := tgt.set! u (old ||| y)
                    ch := true
              if ch then
                M := M.set! (a*N + nd q l) tgt
                go := true
  let mut B := zero.set! 1 s.all
  let mut g2 := true
  while g2 do
    g2 := false
    for p in [0:N] do
      if B[p]! ≠ 0 then
        for u in [0:N] do
          let new := B[u]! ||| (B[p]! &&& (M.getD p #[]).getD u 0)
          if new ≠ B[u]! then
            B := B.set! u new
            g2 := true
  let rows := M.map Array.toList
  return ((rows.extract 0 N).toList, (rows.extract N (2*N)).toList, B.toList)

def hint (s : RegLane.Hint.Src) (F : List (List (List ℕ))) (n : ℕ) : List (List ℕ) × ℕ :=
  let r := close s ((F.map fun x => (x.map List.toArray).toArray).toArray)
  ([r.1.map (packRow n), r.2.1.map (packRow n)], packRow n r.2.2)


end FarMix


/-! From a packed array of undecided tables (96 bits per table, code as in `BB5.Engine.enc`) to the lane masks of `Pair`:
table `m c + j` (`j < m`, `c < C ≤ 96`) goes to lane `96 j + c`. -/

namespace ArrHard

open BeaverBound PairLane FarPack BB5.Engine BB5.Lane

theorem rep_testBit {n : ℕ} (hn : 0 < n) : ∀ w p, (rep n w).testBit p = decide (p % n = 0 ∧ p / n < w) := by
  intro w
  induction w with
  | zero => intro p; simp [rep]
  | succ w ih =>
    intro p
    change (2 ^ n * rep n w + 1).testBit p = _
    rw [Nat.testBit_two_pow_mul_add _ (Nat.one_lt_two_pow (by omega))]
    split_ifs with h
    · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
      cases p with
      | zero => simp
      | succ p => simp [Nat.testBit_succ]
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
      rw [ih, Nat.add_sub_cancel_left, Nat.add_mod_left, Nat.add_div_left _ hn]
      simp

/-- bit `k` of all codes, one lane per table -/
noncomputable def plane (x m C k : ℕ) : ℕ := orL (List.range C) fun c =>
  Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.mod (Nat.shiftRight x (Nat.mul (Nat.mul 96 m) c)) (Nat.pow 2 (Nat.mul 96 m))) k) (rep 96 m)) c
/-- lanes that hold one of the `n` tables -/
noncomputable def lanes (m C n : ℕ) : ℕ := orL (List.range C) fun c => Nat.shiftLeft (rep 96 (min m (n - m * c))) c

theorem orL_bit {l : List ℕ} {f : ℕ → ℕ} {p c : ℕ} (hc : c ∈ l) (h : ∀ c' ∈ l, (f c').testBit p = true → c' = c) :
    (orL l f).testBit p = (f c).testBit p := by
  cases hb : (f c).testBit p with
  | true => exact orL_ge hc hb
  | false =>
    cases ho : (orL l f).testBit p with
    | false => rfl
    | true =>
      obtain ⟨c', hc', h'⟩ := orL_true ho
      rw [h c' hc' h', hb] at h'
      cases h'

theorem shl_bit (y c p : ℕ) : (Nat.shiftLeft y c).testBit p = (decide (c ≤ p) && y.testBit (p - c)) := by
  change (y <<< c).testBit p = _
  rw [Nat.testBit_shiftLeft]

theorem plane_bit {x m C k j c : ℕ} (hC : C ≤ 96) (hc : c < C) (hj : j < m) (hk : k < 96) :
    (plane x m C k).testBit (96 * j + c) = x.testBit (96 * (m * c + j) + k) := by
  unfold plane
  have term : ∀ c' p, (Nat.shiftLeft (Nat.land (Nat.shiftRight (Nat.mod (Nat.shiftRight x (Nat.mul (Nat.mul 96 m) c'))
      (Nat.pow 2 (Nat.mul 96 m))) k) (rep 96 m)) c').testBit p =
      (decide (c' ≤ p) && ((((x >>> (96 * m * c')) % 2 ^ (96 * m)) >>> k).testBit (p - c') &&
        decide ((p - c') % 96 = 0 ∧ (p - c') / 96 < m))) := by
    intro c' p
    rw [shl_bit]
    congr 1
    change ((((x >>> (96 * m * c')) % 2 ^ (96 * m)) >>> k) &&& rep 96 m).testBit _ = _
    rw [Nat.testBit_and, rep_testBit (by decide)]
  rw [orL_bit (List.mem_range.mpr hc) (fun c' hc' h => ?_), term]
  · rw [show 96 * j + c - c = 96 * j by omega, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    have e1 : decide (c ≤ 96 * j + c) = true := by simp
    have e2 : decide (96 * j % 96 = 0 ∧ 96 * j / 96 < m) = true := by simp [hj]
    have e3 : decide (k + 96 * j < 96 * m) = true := by simp; omega
    rw [e1, e2, e3, Bool.true_and, Bool.true_and, Bool.and_true]
    congr 1
    ring
  · rw [term] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have := List.mem_range.mp hc'
    omega

theorem lanes_bit {m C n j c : ℕ} (hC : C ≤ 96) (hc : c < C) (hj : j < m) (hn : m * c + j < n) :
    (lanes m C n).testBit (96 * j + c) = true := by
  unfold lanes
  refine orL_ge (List.mem_range.mpr hc) ?_
  rw [shl_bit, show 96 * j + c - c = 96 * j by omega, rep_testBit (by decide)]
  have e2 : 96 * j % 96 = 0 ∧ 96 * j / 96 < min m (n - m * c) := by
    refine ⟨by omega, ?_⟩
    rw [Nat.mul_div_cancel_left _ (by decide)]
    omega
  rw [decide_eq_true e2]
  simp

/-- The batch of an array of `n` tables, read as it is or mirrored. -/
noncomputable def batchOf (x m C n : ℕ) (mirror : Bool) (LS RS f g : List ℕ) : Pair where
  LS := LS
  RS := RS
  f := f
  g := g
  all := lanes m C n
  N := mp (fun q => mp (fun a => mp (fun t => plane x m C (Nat.add (Nat.add (Nat.mul 42 a) (Nat.mul 6 (Nat.add 2 t))) q)) [0, 1, 2, 3, 4]) [0, 1]) [0, 1, 2, 3, 4]
  W := mp (fun q => mp (fun a => plane x m C (Nat.add (Nat.mul 42 a) q)) [0, 1]) [0, 1, 2, 3, 4]
  V := mp (fun q => mp (fun a => bif mirror then Nat.xor (lanes m C n) (plane x m C (Nat.add (Nat.add (Nat.mul 42 a) 6) q))
    else plane x m C (Nat.add (Nat.add (Nat.mul 42 a) 6) q)) [0, 1]) [0, 1, 2, 3, 4]

theorem bits5 : ∀ e0 e1 e2 e3 e4 : Fin 2, ∀ q : Fin 5,
    (e0.val + e1.val*2 + e2.val*4 + e3.val*8 + e4.val*16).testBit q.val =
      decide ((match q with | 0 => e0 | 1 => e1 | 2 => e2 | 3 => e3 | 4 => e4 : Fin 2).val = 1) := by decide +kernel

theorem rowv_bit (tb : Program 5) (a : Fin 2) (c : ℕ) (q : Fin 5) :
    (rowv tb none a c).testBit q.val = decide (eb false (tb.get (q, a)) c = 1) := by
  have f : ∀ e, eb false e c < 2 := fun e => Nat.lt_succ_of_le (eb_le false e c)
  have := bits5 ⟨_, f (tb.get (0, a))⟩ ⟨_, f (tb.get (1, a))⟩ ⟨_, f (tb.get (2, a))⟩ ⟨_, f (tb.get (3, a))⟩ ⟨_, f (tb.get (4, a))⟩ q
  unfold rowv
  simp only [reduceCtorEq, decide_false]
  rw [this]
  fin_cases q <;> rfl

theorem enc_bit (tb : Program 5) (q : Fin 5) (a : Fin 2) (c : ℕ) (hc : c < 7) :
    (enc tb).testBit (42 * a.val + 6 * c + q.val) = decide (eb false (tb.get (q, a)) c = 1) := by
  have lt : ∀ a c, rowv tb none a c < 2 ^ 6 := fun a c => (rowv_lt tb none a c).trans (by decide)
  have hq := q.isLt
  have row : ∀ a : Fin 2, (pk 6 (rowv tb none a) 7).testBit (6 * c + q.val) = decide (eb false (tb.get (q, a)) c = 1) := by
    intro a
    rw [testBit_pk (by decide) (lt a), show (6 * c + q.val) / 6 = c by omega, show (6 * c + q.val) % 6 = q.val by omega, rowv_bit]
    simp [hc]
  have b0 : pk 6 (rowv tb none 0) 7 < 2 ^ 42 := pk_lt (S := 6) (lt 0) 7
  unfold enc
  rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ b0]
  fin_cases a
  · rw [if_pos (by simp only; omega)]
    simpa using row 0
  · rw [if_neg (by simp only; omega)]
    have := row 1
    simpa [Nat.add_assoc] using this

theorem holds {x m C n : ℕ} {mirror : Bool} {LS RS f g : List ℕ} (hC : C ≤ 96) {j c : ℕ} (hc : c < C) (hj : j < m)
    (hn : m * c + j < n) {tb : Program 5} (htb : enc tb = lane 96 x (m * c + j) % 2 ^ 84) :
    (batchOf x m C n mirror LS RS f g).Holds (96 * j + c) (if mirror then tb.flip else tb) := by
  have key : ∀ (q : Fin 5) (a : Fin 2) (e : ℕ), e < 7 →
      (plane x m C (42 * a.val + 6 * e + q.val)).testBit (96 * j + c) = decide (eb false (tb.get (q, a)) e = 1) := by
    intro q a e he
    have hq := q.isLt
    have ha := a.isLt
    rw [plane_bit hC hc hj (by omega), ← enc_bit tb q a e he, htb, lane, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
    have h1 : decide (42 * a.val + 6 * e + q.val < 84) = true := by simp; omega
    have h2 : decide (42 * a.val + 6 * e + q.val < 96) = true := by simp; omega
    rw [h1, h2, Bool.true_and, Bool.true_and]
  have hall := lanes_bit hC hc hj hn
  have nx : ∀ (q : Fin 5) (a : Fin 2) (t : Fin 5), (batchOf x m C n mirror LS RS f g).nx q.val a.val t.val =
      plane x m C (42 * a.val + 6 * (2 + t.val) + q.val) := by
    intro q a t; fin_cases q <;> fin_cases a <;> fin_cases t <;> rfl
  have wr : ∀ (q : Fin 5) (a : Fin 2), (batchOf x m C n mirror LS RS f g).wr q.val a.val = plane x m C (42 * a.val + 6 * 0 + q.val) := by
    intro q a; fin_cases q <;> fin_cases a <;> rfl
  have lf : ∀ (q : Fin 5) (a : Fin 2), (batchOf x m C n mirror LS RS f g).lf q.val a.val =
      bif mirror then Nat.xor (lanes m C n) (plane x m C (42 * a.val + 6 * 1 + q.val)) else plane x m C (42 * a.val + 6 * 1 + q.val) := by
    intro q a; fin_cases q <;> fin_cases a <;> rfl
  have get : ∀ k, (if mirror then tb.flip else tb).get k = (tb.get k).map fun m => if mirror then m.flip else m := by
    intro k
    cases mirror
    · simp
    · simpa using get_flip tb k
  refine ⟨hall, ?_, ?_, ?_, ?_⟩
  · intro q a h t ht
    rw [get, Option.map_eq_none_iff] at h
    rw [nx q a ⟨t, ht⟩, key q a _ (by simp only; omega), h]
    simp [eb]
  · intro q a m' h
    rw [get] at h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have e : (if mirror then m.flip else m).state = m.state := by cases mirror <;> rfl
    rw [e, nx q a m.state, key q a _ (by have := m.state.isLt; omega), hm]
    have := m.state.isLt
    simp only [eb]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp
  · intro q a m' h
    rw [get] at h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have e : (if mirror then m.flip else m).write = m.write := by cases mirror <;> rfl
    rw [e, wr, key q a 0 (by decide), hm]
    rfl
  · intro q a m' h
    rw [get] at h
    obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    have h1 := key q a 1 (by decide)
    rw [hm] at h1
    have h2 : decide (eb false (some m) 1 = 1) = m.left := by cases hl : m.left <;> simp [eb, hl]
    rw [h2] at h1
    rw [lf]
    cases mirror
    · exact h1
    · change (_ ^^^ _ : ℕ).testBit _ = !m.left
      rw [Nat.testBit_xor, hall, h1]; simp

/-- What the engine needs for an array of undecided tables, with a certificate instead of `TB`. -/
def Covered (x n : ℕ) : Prop := ∀ i < n, ∀ tb : Program 5, enc tb = lane 96 x i % 2 ^ 84 → TabReg tb

theorem covered_of {x m C n : ℕ} {mirror : Bool} {LS RS f g : List ℕ} (hm : 0 < m) (hC : C ≤ 96) (hn : n ≤ m * C)
    (h : ∀ i < 96 * m, ∀ tb : Program 5, (batchOf x m C n mirror LS RS f g).Holds i tb → TabReg tb) : Covered x n := by
  intro i hi tb htb
  have e : m * (i / m) + i % m = i := Nat.div_add_mod i m
  have hc : i / m < C := Nat.div_lt_of_lt_mul (by omega)
  have hj := Nat.mod_lt i hm
  have h1 := holds (mirror := mirror) (LS := LS) (RS := RS) (f := f) (g := g) (n := n) hC hc hj (by rw [e]; exact hi) (by rw [e]; exact htb)
  have h2 := h _ (by omega) _ h1
  cases mirror
  · simpa using h2
  · exact tabReg_flip (by simpa using h2)

/-! Untrusted: the same masks, computed while the file is read, as input for the hint builders. -/

def repC (n w : ℕ) : ℕ := (List.range w).foldl (fun acc _ => (acc <<< n) + 1) 0
def lanesC (m C n : ℕ) : ℕ := Id.run do
  let mut out := 0
  for c in [0:C] do out := out ||| (repC 96 (min m (n - m*c)) <<< c)
  return out
end ArrHard

/-! The leaf: left-over tables are looked up in class arrays, and every class array has its own check. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

theorem okA_of_covered {x n : ℕ} (h : ArrHard.Covered x n) : okA (10, n, x) :=
  fun i hi tb code _ => treeR_of_tab (h i hi tb code)

/-- Part of a class array: class number, first position, length. -/
def slA (Cs : List AD) (s : ℕ × ℕ × ℕ) : AD :=
  ((nthR s.1 Cs).1, s.2.2, Nat.mod (Nat.shiftRight (nthR s.1 Cs).2.2 (Nat.mul 96 s.2.1)) (Nat.shiftLeft 1 (Nat.mul 96 s.2.2)))

theorem slA_ok {Cs : List AD} (h : ∀ x ∈ Cs, okA x) {s : ℕ × ℕ × ℕ} (fit : s.2.1 + s.2.2 ≤ (nthR s.1 Cs).2.1) :
    okA (slA Cs s) := by
  intro i hi
  have hi : i < s.2.2 := hi
  have g : Good (nthR s.1 Cs).1 (lane 96 (nthR s.1 Cs).2.2 (s.2.1 + i)) := nthR_ok h s.1 (s.2.1 + i) (by change _ < (nthR s.1 Cs).2.1; omega)
  have e : lane 96 (slA Cs s).2.2 i = lane 96 (nthR s.1 Cs).2.2 (s.2.1 + i) := by
    change ((((nthR s.1 Cs).2.2 >>> (96 * s.2.1)) % (1 <<< (96 * s.2.2))) >>> (96 * i)) % 2^96 =
      ((nthR s.1 Cs).2.2 >>> (96 * (s.2.1 + i))) % 2^96
    rw [Nat.one_shiftLeft]
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hj : j < 96
    · have : 96 * i + j < 96 * s.2.2 := by omega
      simp only [hj, this, decide_true, Bool.true_and]
      congr 1
      ring
    · simp [hj]
  change Good (nthR s.1 Cs).1 (lane 96 (slA Cs s).2.2 i)
  rw [e]
  exact g

/-- Go on with a literal. -/
def forceB (x : ℕ) (f : ℕ → Bool) : Bool := Nat.rec (motive := fun _ => Bool) (f 0) (fun m _ => f (Nat.succ m)) x
theorem forceB_eq (x : ℕ) (f : ℕ → Bool) : forceB x f = f x := by cases x <;> rfl

def digit (h i : ℕ) : ℕ := Nat.mod (Nat.shiftRight h (Nat.mul 20 i)) 0x100000

/-- Every table of `x` is found in one of the parts `Ys`; the hint gives part and position, 20 bits per table. -/
def splitA (x : AD) (Ys : List AD) (h n : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih i g => forceB (Nat.div (digit h g) 0x2000) fun s => both (Nat.ble x.1 (nthR s Ys).1)
      (both (Nat.ble (Nat.succ (Nat.mod (digit h g) 0x2000)) (nthR s Ys).2.1)
        (both (Nat.beq (wcode x.2.2 i) (wcode (nthR s Ys).2.2 (Nat.mod (digit h g) 0x2000))) (ih (Nat.succ i) (Nat.succ g))))) n

theorem splitA_succ (x : AD) (Ys : List AD) (h n i g : ℕ) : splitA x Ys h (n+1) i g =
    forceB (Nat.div (digit h g) 0x2000) fun s => both (Nat.ble x.1 (nthR s Ys).1)
      (both (Nat.ble (Nat.succ (Nat.mod (digit h g) 0x2000)) (nthR s Ys).2.1)
        (both (Nat.beq (wcode x.2.2 i) (wcode (nthR s Ys).2.2 (Nat.mod (digit h g) 0x2000)))
          (splitA x Ys h n (Nat.succ i) (Nat.succ g)))) := rfl

theorem splitA_ok {x : AD} {Ys : List AD} {h n i g : ℕ} (ok : splitA x Ys h n i g = true) (hY : ∀ y ∈ Ys, okA y) :
    ∀ k, k < n → Good x.1 (lane 96 x.2.2 (i + k)) := by
  induction n generalizing i g with
  | zero => intro k hk; omega
  | succ n ih =>
    rw [splitA_succ, forceB_eq] at ok
    obtain ⟨o1, ok⟩ := both_true ok
    obtain ⟨o2, ok⟩ := both_true ok
    obtain ⟨o3, o4⟩ := both_true ok
    intro k hk
    cases k with
    | zero =>
      intro tb code card
      refine nthR_ok hY _ _ (Nat.le_of_ble_eq_true o2) tb ?_ (card.trans (Nat.le_of_ble_eq_true o1))
      have e1 : ∀ a j : ℕ, lane 96 a j % 2^84 = wcode a j := fun a j =>
        Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))
      rw [code, Nat.add_zero, e1, beq_eq o3]
      exact (e1 _ _).symm
    | succ k =>
      have := ih (i := i+1) o4 k (by omega)
      rwa [show i + 1 + k = i + (k+1) by omega] at this

def splitG (Ys : List AD) (h : ℕ) : List AD → ℕ → Bool
  | [], _ => true
  | x :: xs, g => both (splitA x Ys h x.2.1 0 g) (splitG Ys h xs (Nat.add g x.2.1))

def slOK (Cs : List AD) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | s :: ss => both (Nat.ble (Nat.add s.2.1 s.2.2) (nthR s.1 Cs).2.1) (slOK Cs ss)

/-- Parts of class arrays and positions for the left-over tables of one group. -/
abbrev Where := List (ℕ × ℕ × ℕ) × ℕ

def DecC (Cs R : List AD) (w : Where) : Prop := both (slOK Cs w.1) (splitG (w.1.map (slA Cs)) w.2 R 0) = true

theorem splitG_ok {Ys : List AD} {h : ℕ} (hY : ∀ y ∈ Ys, okA y) {R : List AD} {g : ℕ} (ok : splitG Ys h R g = true) :
    ∀ x ∈ R, okA x := by
  induction R generalizing g with
  | nil => intro x hx; cases hx
  | cons r R ih =>
    obtain ⟨a, b⟩ := both_true ok
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · intro i hi
      have := splitA_ok a hY i hi
      rwa [Nat.zero_add] at this
    · exact ih b x hx

theorem slOK_mem {Cs : List AD} {ss : List (ℕ × ℕ × ℕ)} (h : slOK Cs ss = true) :
    ∀ s ∈ ss, s.2.1 + s.2.2 ≤ (nthR s.1 Cs).2.1 := by
  induction ss with
  | nil => intro s hs; cases hs
  | cons t ts ih =>
    obtain ⟨a, b⟩ := both_true h
    intro s hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact Nat.le_of_ble_eq_true a
    · exact ih b s hs

theorem decC_ok {Cs R : List AD} {w : Where} (h : DecC Cs R w) (hC : ∀ x ∈ Cs, okA x) : ∀ x ∈ R, okA x := by
  obtain ⟨h1, h2⟩ := both_true h
  refine splitG_ok (fun y hy => ?_) h2
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
  exact slA_ok hC (slOK_mem h1 s hs)

/-- Lane batches of the given sizes decide the tables from position `p` on. -/
def chunksQ (S T : ℕ) (last : Bool) (Ds : List ℕ) (D nd : ℕ) : List ℕ → ℕ → Bool
  | [], p => Nat.ble nd p
  | n :: ns, p => both (chkD S T n p last Ds D) (chunksQ S T last Ds D nd ns (Nat.add p n))

theorem chunksQ_ok {S T c : ℕ} {last : Bool} {Ds : List ℕ} {D nd : ℕ} {ns : List ℕ} (hl : last = true → c ≤ 1) {p : ℕ}
    (ok : chunksQ S T last Ds D nd ns p = true) :
    ∀ j, p ≤ j → j < nd → Good c (lane 96 D j) := by
  induction ns generalizing p with
  | nil => intro j h1 h2; have := Nat.le_of_ble_eq_true ok; omega
  | cons n ns ih =>
    obtain ⟨o1, o2⟩ := both_true ok
    intro j h1 h2
    by_cases h : j < p + n
    · intro tb code card
      refine chkD_sound (c := c) o1 hl (i := j - p) (by omega) ?_ card
      rw [show p + (j - p) = j by omega, code]
      exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))
    · exact ih o2 j (by change p + n ≤ j; omega) h2

theorem lanes_ok {S T c : ℕ} {last : Bool} {Ds : List ℕ} {x : AD} {ns : List ℕ} (hl : last = true → c ≤ 1) (hc : x.1 = c)
    (ok : chunksQ S T last Ds x.2.2 x.2.1 ns 0 = true) : okA x := by
  subst hc
  exact fun j hj => chunksQ_ok hl ok j (Nat.zero_le j) hj

end BB5.Engine

/-! Data for the leaf, computed while the file is read; the kernel checks the result. -/

namespace BB5.Engine
open BB5.Lane

def at2 {α : Type} [Inhabited α] (a : Array (Array α)) (g i : ℕ) : α := (a.getD g #[]).getD i default

/-- Join many small numbers, `W` bits each, by halves. -/
def joinW (W : ℕ) (f : ℕ → ℕ) (lo n : ℕ) : ℕ → ℕ
  | 0 => (List.range n).foldr (fun i acc => (acc <<< W) ||| f (lo + i)) 0
  | k+1 => if n ≤ 16 then (List.range n).foldr (fun i acc => (acc <<< W) ||| f (lo + i)) 0 else
      let h := n / 2
      joinW W f lo h k ||| (joinW W f (lo + h) (n - h) k <<< (W * h))

def pack96 (xs : Array ℕ) : ℕ := joinW 96 (fun i => xs.getD i 0) 0 xs.size 40

/-- Positions of the bits of a long mask with `n` bits. -/
def bitsOf (mask n : ℕ) : Array ℕ := Id.run do
  let mut out := #[]
  for k in [0:n/4096+1] do
    let b := (mask >>> (4096*k)) % 2^4096
    if b ≠ 0 then
      for j in [0:64] do
        let mut w := (b >>> (64*j)) % 2^64
        while w ≠ 0 do
          let z := Nat.log2 w
          out := out.push (4096*k + 64*j + z)
          w := w ^^^ (1 <<< z)
  return out

/-- Bit masks of the table entries, one bit per table. -/
def planes (cs : Array ℕ) : RegLane.Hint.Src :=
  let lo := cs.map (· % 2^42)
  let hi := cs.map fun c => (c >>> 42) % 2^42
  let pl := fun (a b : ℕ) => joinW 32 (fun k => Id.run do
    let mut w := 0
    for i in [0:32] do
      if ((if a = 0 then lo else hi).getD (32*k+i) 0).testBit b then w := w ||| (1 <<< i)
    return w) 0 (cs.size/32+1) 40
  let tab := fun (h : ℕ → ℕ → ℕ) => (Array.range 5).map fun q => (Array.range 2).map fun a => h q a
  ⟨0, #[], 2^cs.size - 1, (Array.range 5).map fun q => (Array.range 2).map fun a => (Array.range 5).map fun t => pl a (6*(2+t)+q),
    tab fun q a => pl a q, tab fun q a => pl a (6+q)⟩

/-- `PairLane.Hint.closeS` with a worklist: only new lanes of a class are passed on. Classes `((2 q + a) A + l) B + r`. -/
def closeW (s : RegLane.Hint.Src) (B : ℕ) (g : Array ℕ) : Array ℕ := Id.run do
  let A := s.D
  let pre := fun (d : Array ℕ) (D : ℕ) => Id.run do
    let mut out : Array (Array (ℕ × ℕ)) := Array.replicate D #[]
    for l in [0:D] do
      for a in [0:2] do out := out.modify d[2*l+a]! (·.push (a, l))
    return out
  let pL := pre s.d A
  let pR := pre g B
  let mut mv : Array (Array (ℕ × ℕ × ℕ × Bool)) := Array.replicate 10 #[]
  for q in [0:5] do
    for a in [0:2] do
      for t in [0:5] do
        for b in [0:2] do
          for left in [false, true] do
            let m := s.ins left q a t b
            if m ≠ 0 then mv := mv.modify (2*q+a) (·.push (t, b, m, left))
  let mut S : Array ℕ := (Array.replicate (10*A*B) 0).set! 0 s.all
  let mut N := S
  let mut todo : Array ℕ := #[0]
  let mut hd := 0
  while hd < todo.size do
    let v := todo[hd]!
    hd := hd + 1
    let x := N[v]!
    N := N.set! v 0
    let r := v % B
    let l := v / B % A
    for (t, b, m, left) in mv[v / (A*B)]! do
      let y := x &&& m
      if y ≠ 0 then
        for (a', p) in (if left then pL[l]! else pR[r]!) do
          let k := if left then ((2*t+a')*A + p)*B + g[2*r+b]! else ((2*t+a')*A + s.d[2*l+b]!)*B + p
          let z := S[k]!
          let n := z ||| y
          if n ≠ z then
            S := S.set! k n
            if N[k]! = 0 then todo := todo.push k
            N := N.modify k (· ||| (y ^^^ (y &&& z)))
  return S

/-- Tables of `s` that the automaton pair certifies: the closure of `closeW`, but a table is dropped as soon as it meets a missing entry. -/
def pairMask (s : RegLane.Hint.Src) (A : ℕ) (f : Array ℕ) (B : ℕ) (g : Array ℕ) : ℕ := Id.run do
  let pre := fun (d : Array ℕ) (D : ℕ) => Id.run do
    let mut out : Array (Array (ℕ × ℕ)) := Array.replicate D #[]
    for l in [0:D] do
      for a in [0:2] do out := out.modify d[2*l+a]! (·.push (a, l))
    return out
  let pL := pre f A
  let pR := pre g B
  let mut mv : Array (Array (ℕ × ℕ × ℕ × Bool)) := Array.replicate 10 #[]
  let mut mis : Array ℕ := #[]
  for q in [0:5] do
    for a in [0:2] do
      mis := mis.push (s.all ^^^ (s.all &&& ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0))
      for t in [0:5] do
        for b in [0:2] do
          for left in [false, true] do
            let m := s.ins left q a t b
            if m ≠ 0 then mv := mv.modify (2*q+a) (·.push (t, b, m, left))
  let mut S : Array ℕ := (Array.replicate (10*A*B) 0).set! 0 s.all
  let mut N := S
  let mut todo : Array ℕ := #[0]
  let mut hd := 0
  let mut live := s.all
  while hd < todo.size do
    let v := todo[hd]!
    hd := hd + 1
    let x0 := N[v]! &&& live
    N := N.set! v 0
    if x0 ≠ 0 then
      let bad := x0 &&& mis[v / (A*B)]!
      let x := x0 ^^^ bad
      live := live ^^^ bad
      if x ≠ 0 then
        let r := v % B
        let l := v / B % A
        for (t, b, m, left) in mv[v / (A*B)]! do
          let y := x &&& m
          if y ≠ 0 then
            for (a', p) in (if left then pL[l]! else pR[r]!) do
              let k := if left then ((2*t+a')*A + p)*B + g[2*r+b]! else ((2*t+a')*A + f[2*l+b]!)*B + p
              let z := S[k]!
              let n := z ||| y
              if n ≠ z then
                S := S.set! k n
                if N[k]! = 0 then todo := todo.push k
                N := N.modify k (· ||| (y ^^^ (y &&& z)))
  return live

/-- Long lanes: 1 = repeats, 2 = stuck, 0 = neither. -/
def laneKind (S T : ℕ) (Ds : List ℕ) (cs : Array ℕ) : Array ℕ := Id.run do
  let mut out := #[]
  for k in [0:(cs.size+31)/32] do
    let ws := cs.extract (32*k) (32*k+32)
    let N := ws.size
    let o := ones S N
    let T0 := packW S (ws.map (· % 2^42))
    let T1 := packW S (ws.map fun w => (w >>> 42) % 2^42)
    let H := hist (step (2^S-1) T0 (T0 ^^^ T1) o (o * 0x7df7df7df7df) (o * 0x1041041) (o * 31)) T ⟨o, 0, 0, 0, 0, 0⟩ []
    let z := get H 0
    let al := bitAt o (z.K + o * 31) 5
    let lp := al &&& loops (S-1) (2^(S-1)-1) o (get H) z Ds
    for i in [0:N] do
      out := out.push (if (lp >>> (S*i)) % 2 = 1 then 1 else if (al >>> (S*i)) % 2 = 0 then 2 else 0)
  return out

/-- Bit masks of many tables with few operations on long numbers; table `i` of `n` sits in lane `96 (i % m) + i / m`, `m = (n + 95) / 96`. -/
def srcR (rows : Array ℕ) (m n : ℕ) (mirror : Bool) (D : ℕ) (d : Array ℕ) : RegLane.Hint.Src := Id.run do
  let r := ArrHard.repC 96 m
  let mut all := 0
  for c in [0:rows.size] do all := all ||| ((if n - m*c ≥ m then r else ArrHard.repC 96 (n - m*c)) <<< c)
  let pl := fun k => Id.run do
    let mut out := 0
    for c in [0:rows.size] do out := out ||| (((rows[c]! >>> k) &&& r) <<< c)
    return out
  let tab := fun (h : ℕ → ℕ → ℕ) => (Array.range 5).map fun q => (Array.range 2).map fun a => h q a
  return ⟨D, d, all, (Array.range 5).map fun q => (Array.range 2).map fun a => (Array.range 5).map fun t => pl (42*a + 6*(2+t) + q),
    tab fun q a => pl (42*a + q), tab fun q a => if mirror then all ^^^ pl (42*a + 6 + q) else pl (42*a + 6 + q)⟩
def planesB (cs : Array ℕ) : RegLane.Hint.Src :=
  let m := (cs.size+95)/96
  srcR ((Array.range 96).map fun c => pack96 (cs.extract (m*c) (m*c+m))) m cs.size false 0 #[]

/-- First pair that certifies each table, 99 for none; only the tables that are left are packed again. -/
def pairBlock (lib : Array (ℕ × Array ℕ)) (prs : Array (ℕ × ℕ)) (cs : Array ℕ) : Array ℕ := Id.run do
  let mut cl := Array.replicate cs.size 99
  let mut ix := Array.range cs.size
  let mut s := planesB cs
  let mut rem := s.all
  let mut left := cs.size
  for p in [0:prs.size] do
    if rem ≠ 0 then
      let (f, g) := prs[p]!
      let (A, fd) := lib[f]!
      let (B, gd) := lib[g]!
      let m := rem &&& pairMask s A fd B gd
      if m ≠ 0 then
        let w := (ix.size + 95) / 96
        for b in bitsOf m (96*w) do
          cl := cl.set! ix[w*(b%96) + b/96]! p
          left := left - 1
        rem := rem ^^^ m
        if 4 * left < 3 * ix.size then
          ix := ix.filter fun i => cl[i]! = 99
          s := planesB (ix.map fun i => cs[i]!)
          rem := s.all
  return cl

/-- Classes: 0-40 pairs, 50 loops by step 127, 51 stuck by 127, 52 and 53 the same for 255, 98 and 100 stuck with two or three open entries,
99 not decided yet. `pool` holds the allowed open entries and the code. -/
def classify (lib : Array (ℕ × Array ℕ)) (prs : Array (ℕ × ℕ)) (ds127 ds255 : List ℕ) (pool : Array (ℕ × ℕ)) : Array ℕ := Id.run do
  let cs := pool.map Prod.snd
  let mut cl := Array.mkEmpty cs.size
  for b in [0:(cs.size+131071)/131072] do cl := cl ++ pairBlock lib prs (cs.extract (131072*b) (131072*b+131072))
  for (S, T, Ds, k) in [(128, 127, ds127, 50), (256, 255, ds255, 52)] do
    let ix := (Array.range cs.size).filter fun i => cl[i]! = 99
    let r := laneKind S T Ds (ix.map fun i => cs[i]!)
    for j in [0:ix.size] do
      let i := ix[j]!
      if r[j]! = 1 then cl := cl.set! i k
      else if r[j]! = 2 then cl := cl.set! i (if pool[i]!.1 ≤ 1 then k+1 else if pool[i]!.1 = 2 then 98 else 100)
  return cl

/-- Join parts of 1200 tables: long literals are slow to compile, so class arrays are stored in parts. -/
def joinP (xs : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.lor x (Nat.shiftLeft ih 115200)) xs
def joinPs (xs : List (ℕ × ℕ × List ℕ)) : List AD := xs.map fun p => (p.1, p.2.1, joinP p.2.2)

def poolOf (R : List AD) : Array (ℕ × ℕ) := R.foldl (fun acc x => acc ++ (codes x).map fun w => (x.1, w % 2^84)) #[]

/-- Class of a table with automaton number or mark `a`: 1023 open, 1022 and 1021 lanes with 1023 steps, 1020 and 1019 with 4095 steps,
1018 and 1017 with 8191 steps (each time: stuck, or repeats), 1016 own certificate, otherwise an automaton. -/
def kindOf (a : ℕ) (batch : Array ℕ) : ℕ :=
  if a = 1023 then 97 else if a = 1022 then 55 else if a = 1021 then 54 else if a = 1020 then 57 else if a = 1019 then 56 else
  if a = 1018 then 59 else if a = 1017 then 58 else if a = 1016 then 96 else 60 + batch.getD a 0

/-- Largest number of tables in a piece. Classes 98, 100 and 102 are split once more. -/
def capOf (k : ℕ) : ℕ := if k < 50 then 38400 else if k < 52 then 4096 else if k < 54 then 1024 else if k < 56 then 128 else if k < 60 then 8 else if k < 96 then 2400 else if k < 98 then 4096 else 16

/-- Decode `n` numbers from `x`; number `s` takes `fr[s]` of the 4096 slots (asymmetric numeral system, one big number). -/
def unpick (fr : Array ℕ) (n x : ℕ) : Array ℕ := Id.run do
  let mut slot : Array ℕ := #[]
  let mut start : Array ℕ := #[]
  for s in [0:fr.size] do
    start := start.push slot.size
    slot := slot ++ Array.replicate fr[s]! s
  let mut x := x
  let mut out := #[]
  for _ in [0:n] do
    let r := x % 4096
    let s := slot[r]!
    out := out.push s
    x := fr[s]! * (x >>> 12) + (r - start[s]!)
  return out

/-- A piece of the class arrays: class, allowed open entries, codes; and the automata of its tables (classes from 60 to 95). -/
abbrev PieceR := ℕ × ℕ × Array ℕ × Array ℕ
/-- Left-over arrays per group, already classified. `pick`: automaton number or mark for the sorted tables of class 99;
`batch`: far batch per automaton. The tables of classes 96 and 97 are kept in the order of their codes. -/
def mkPlan (pools : Array (Array (ℕ × ℕ))) (cls : Array (Array ℕ)) (pick : Array ℕ) (batch : Array ℕ) : Array PieceR × Array Where := Id.run do
  let mut r99 := #[]
  for g in [0:pools.size] do
    for i in [0:pools[g]!.size] do
      if at2 cls g i = 99 then r99 := r99.push (at2 pools g i).2
  let sorted := r99.qsort (· < ·)
  let mut content : Array (Array ℕ) := Array.replicate 103 #[]
  let mut rank : Std.HashMap ℕ (ℕ × ℕ) := ∅
  for i in [0:sorted.size] do
    let a := pick.getD i 1023
    let k := kindOf a batch
    rank := rank.insert sorted[i]! (a, content[k]!.size)
    if k = 96 ∨ k = 97 then content := content.modify k (·.push sorted[i]!)
  let mut cmax : Array ℕ := Array.replicate 103 10
  for k in [51, 53, 55, 57, 59] do cmax := cmax.set! k 1
  cmax := ((cmax.set! 98 2).set! 100 3).set! 102 2
  let mut pks : Array (Array ℕ) := Array.replicate 103 #[]
  let mut pos : Array (Array (ℕ × ℕ)) := #[]
  for g in [0:pools.size] do
    let mut ps := #[]
    for i in [0:pools[g]!.size] do
      let code := (at2 pools g i).2
      let mut k := at2 cls g i
      let mut p := 0
      if k = 99 then
        let (a, r) := rank.getD code (1023, 0)
        k := kindOf a batch
        p := r
        if k ≥ 60 ∧ k < 96 then pks := pks.modify k (·.push a)
      if k < 96 ∨ k ≥ 98 then
        p := content[k]!.size
        content := content.modify k (·.push (if k ≥ 98 then code + 2^(84 + (scan code 1100).getD 0) else code))
      ps := ps.push (k, p)
    pos := pos.push ps
  let mut base : Array ℕ := Array.replicate 104 0
  let mut pieces : Array PieceR := #[]
  for k in [0:103] do
    base := base.set! k pieces.size
    let xs := content[k]!
    for j in [0:(xs.size + capOf k - 1) / capOf k] do
      let lo := capOf k * j
      pieces := pieces.push (k, cmax[k]!, xs.extract lo (lo + capOf k), pks[k]!.extract lo (lo + capOf k))
  let mut wh := #[]
  for g in [0:pools.size] do
    let mut sl : Array (ℕ × ℕ × ℕ) := #[]
    let mut ds := #[]
    let mut last : Std.HashMap ℕ ℕ := ∅
    for (k, p) in (pos[g]!) do
      let t := base[k]! + p / capOf k
      let o := p % capOf k
      -- a new part for a new array, and when a position no longer fits in 13 bits
      let new := match last[t]? with
        | some s => decide (0x2000 ≤ o - (sl[s]!).2.1)
        | none => true
      if new then
        last := last.insert t sl.size
        sl := sl.push (t, if k = 96 ∨ k = 97 then 0 else o, 0)
      let s := last.getD t 0
      sl := sl.modify s fun (t, a, l) => (t, a, max l (o - a + 1))
      ds := ds.push (s * 0x2000 + (o - (sl[s]!).2.1))
    wh := wh.push (sl.toList, joinW 20 (fun i => ds.getD i 0) 0 ds.size 40)
  return (pieces, wh)

/-- The checked top below each start table (open entries, code), and its number of arrays with three open entries. -/
abbrev Top := Group × ℕ
/-- A start table that repeats at once has no batches and goes to the class arrays. -/
def topG (ds : List ℕ) (s : ℕ × ℕ) : Top :=
  if (scan s.2 63).isNone then (([(s.1, 1, s.2)], []), 0) else
  let b := build 64 63 64 ds s.1 3 #[s.2]
  (conv b, (b.2.2 + 63) / 64)
/-- Arrays with three open entries, for the groups; and the other tables that the tops leave over. -/
def frL (ts : List Top) : List AD := ts.flatMap fun t => (rest t.1).take t.2
def haL (ts : List Top) : List AD := ts.flatMap fun t => (rest t.1).drop t.2

/-- A group with its passed successors packed in one number per batch part: parent (6 bits), count (5 bits), successors (5 bits each). -/
abbrev GroupP := List AD × List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ))
def packPL (xs : PL) : ℕ := xs.foldr (fun p acc => p.1 + 64 * (p.2.length + 32 * p.2.foldr (fun m a => m + 32 * a) acc)) 0
def packG (g : Group) : GroupP := (g.1, g.2.map fun b => (b.1, b.2.1, b.2.2.map fun p => (p.1.length, packPL p.1, p.2.1, p.2.2)))
def unMs (k : ℕ) : ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun _ ih x => Nat.mod x 32 :: ih (Nat.div x 32)) k
def unPL (n : ℕ) : ℕ → PL :=
  Nat.rec (motive := fun _ => ℕ → PL) (fun _ => []) (fun _ ih x =>
    (Nat.mod x 64, unMs (Nat.mod (Nat.div x 64) 32) (Nat.div x 2048)) ::
      ih (Nat.shiftRight x (Nat.add 11 (Nat.mul 5 (Nat.mod (Nat.div x 64) 32))))) n
/-- Unpack; the check runs on this, so nothing about the packing has to be proved. -/
def unG (g : GroupP) : Group := (g.1, g.2.map fun b => (b.1, b.2.1, b.2.2.map fun p => (unPL p.1 p.2.1, p.2.2.1, p.2.2.2)))

def packT (ts : List Top) : List (GroupP × ℕ) := ts.map fun t => (packG t.1, t.2)
def unT (ts : List (GroupP × ℕ)) : List Top := ts.map fun t => (unG t.1, t.2)

/-- `FarMix.close` with whole rows as one number (`n` bits per entry): the product of a row with the matrix of a symbol is needed once for all moves. -/
def closeM (s : RegLane.Hint.Src) (F : Array (Array (Array ℕ))) (n : ℕ) : List (List ℕ) × ℕ := Id.run do
  let D := s.D
  let N := 5*D+1
  let nd := fun (q l : ℕ) => 1 + q*D + l
  let one := (List.range N).foldl (fun x i => x + (1 <<< (n*i))) 0
  let full := 2^n - 1
  let fr := F.map fun x => x.map fun y => y.map (· * one)
  let f := fun (a l l' : ℕ) => ((F.getD a #[]).getD l #[]).getD l' 0
  let mut M : Array ℕ := Array.replicate (2*N) s.all
  -- left moves by next state and scanned symbol there
  let mut mv : Array (Array (ℕ × ℕ × ℕ)) := Array.replicate 10 #[]
  for a in [0:2] do
    for q in [0:5] do
      let ms := s.all ^^^ ((s.nx.getD q #[]).getD a #[]).foldl (· ||| ·) 0
      for l in [0:D] do M := M.set! (a*N + nd q l) ms
      for t in [0:5] do
        for b in [0:2] do
          let r := s.ins false q a t b
          if r ≠ 0 then
            for l in [0:D] do
              for l2 in [0:D] do
                let x := r &&& f b l l2
                if x ≠ 0 then M := M.modify (a*N + nd q l) (· ||| (x <<< (n * nd t l2)))
          let m := s.ins true q a t b
          if m ≠ 0 then mv := mv.modify (2*t+b) (·.push (q, a, m * one))
  let mut now := 1
  let mut row : Array ℕ := Array.replicate (2*N) 1 -- last change of a row, and of the rows of a symbol
  let mut sym : Array ℕ := #[1, 1]
  let mut seen : Array ℕ := Array.replicate (4*N) 0
  let mut old : Array ℕ := Array.replicate (4*N) 0
  let mut ex : Array (ℕ × Array ℕ) := Array.replicate (2*N) (0, #[])
  let mut go := true
  while go do
    go := false
    for a1 in [0:2] do
      for t in [0:5] do
        for l1 in [0:D] do
          let R := a1*N + nd t l1
          for b in [0:2] do
            if row[R]! > seen[2*R+b]! ∨ sym[b]! > seen[2*R+b]! then
              seen := seen.set! (2*R+b) now
              if (ex[R]!).1 < row[R]! then
                let w := M[R]!
                ex := ex.set! R (row[R]!, (Array.range N).map fun i => ((w >>> (n*i)) &&& full) * one)
              let e := (ex[R]!).2
              let mut Q := 0
              for i in [0:N] do
                if e[i]! ≠ 0 then Q := Q ||| (e[i]! &&& M[b*N+i]!)
              if Q ≠ old[2*R+b]! then
                old := old.set! (2*R+b) Q
                for (q, a, m) in mv[2*t+b]! do
                  let z := Q &&& m
                  if z ≠ 0 then
                    let fl := (fr.getD a1 #[]).getD l1 #[]
                    for l in [0:D] do
                      let k := a*N + nd q l
                      let x := M[k]!
                      let y := x ||| (z &&& fl[l]!)
                      if y ≠ x then
                        now := now + 1
                        M := M.set! k y
                        row := row.set! k now
                        sym := sym.set! a now
                        go := true
  let mut B := s.all <<< n
  let mut g2 := true
  while g2 do
    g2 := false
    for p in [0:N] do
      let x := (B >>> (n*p)) &&& full
      if x ≠ 0 then
        let y := B ||| ((x * one) &&& M[p]!)
        if y ≠ B then
          B := y
          g2 := true
  return ([(M.extract 0 N).toList, (M.extract N (2*N)).toList], B)

def hintM (s : RegLane.Hint.Src) (F : List (List (List ℕ))) (n : ℕ) : List (List ℕ) × ℕ :=
  closeM s ((F.map fun x => (x.map List.toArray).toArray).toArray) n

end BB5.Engine

/-! Block closures: a finite graph whose edges carry blocks of `l` cells describes both half tapes; macro nodes
(state, side of entry, popped node, kept node) are closed under running the table through one block.
Such a closure gives `TabReg`. No set theory. -/

namespace BlkClo
open BeaverBound

section
variable (D : ℕ → ℕ → ℕ) (E : ℕ → ℕ → ℕ → Prop) (ND : ℕ → ℕ → ℕ → ℕ → Prop)

/-- State `q` on symbol `a` inside a block, `k` cells `u` to the left, `m` cells `v` to the right (nearest cell lowest),
between graph nodes `x` and `y`: the run leaves the block and arrives at a macro node. -/
inductive Good (x y : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | ri {q a k u m v z} : D q a = z + 1 → z % 2 = 1 → Good x y (z/4) (v%2) (k+1) (2*u + z/2%2) m (v/2) → Good x y q a k u (m+1) v
  | ro {q a k u v z x'} : D q a = z + 1 → z % 2 = 1 → E x (2*u + z/2%2) x' → ND (z/4) 0 y x' → Good x y q a k u 0 v
  | li {q a k u m v z} : D q a = z + 1 → z % 2 = 0 → Good x y (z/4) (u%2) k (u/2) (m+1) (2*v + z/2%2) → Good x y q a (k+1) u m v
  | lo {q a u m v z y'} : D q a = z + 1 → z % 2 = 0 → E y (2*v + z/2%2) y' → ND (z/4) 1 x y' → Good x y q a 0 u m v
end

variable {D : ℕ → ℕ → ℕ} {E : ℕ → ℕ → ℕ → Prop} {ND : ℕ → ℕ → ℕ → ℕ → Prop}

abbrev Cell (N l : ℕ) := Fin N × Fin l × Fin (2^l)

/-- cell by cell version of the graph -/
def Ce (E : ℕ → ℕ → ℕ → Prop) {N l : ℕ} (b : ℕ) (n n' : Cell N l) : Prop :=
  (n'.2.1.val = n.2.1.val + 1 ∧ n'.1 = n.1 ∧ n'.2.2.val = 2 * n.2.2.val + b) ∨
  (n.2.1.val + 1 = l ∧ n'.2.1.val = 0 ∧ n'.2.2.val = 0 ∧ E n.1 (2 * n.2.2.val + b) n'.1)

def st (E : ℕ → ℕ → ℕ → Prop) {N l : ℕ} (b : Fin 2) (X : Set (Cell N l)) : Set (Cell N l) := {n' | ∃ n ∈ X, Ce E b.val n n'}

def Z {N l : ℕ} (r : ℕ) : Set (Cell N l) := {n | n.1.val = r ∧ n.2.2.val = 0}
def far (E : ℕ → ℕ → ℕ → Prop) {N l : ℕ} (r : ℕ) : Set (Cell N l) := {n | ∃ i, n ∈ (st E 0)^[i] (Z r)}

theorem far_fix {N l r : ℕ} (hr : E r 0 r) : st E 0 (far E r) = (far E r : Set (Cell N l)) := by
  ext n
  constructor
  · rintro ⟨n0, ⟨i, hi⟩, hn⟩
    exact ⟨i + 1, by rw [Function.iterate_succ_apply']; exact ⟨n0, hi, hn⟩⟩
  · rintro ⟨i, hi⟩
    cases i with
    | succ i => rw [Function.iterate_succ_apply'] at hi; obtain ⟨n0, h0, h1⟩ := hi; exact ⟨n0, ⟨i, h0⟩, h1⟩
    | zero =>
      obtain ⟨⟨x, hx⟩, ⟨k, hk⟩, ⟨u, hu⟩⟩ := n
      obtain ⟨rfl, rfl⟩ : x = r ∧ u = 0 := hi
      cases k with
      | succ k => exact ⟨(⟨x, hx⟩, ⟨k, by omega⟩, ⟨0, hu⟩), ⟨0, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
      | zero => exact ⟨(⟨x, hx⟩, ⟨l - 1, by omega⟩, ⟨0, hu⟩), ⟨0, rfl, rfl⟩, Or.inr ⟨by simp only; omega, rfl, rfl, by simpa using hr⟩⟩

theorem tabReg_of_blocks {tb : Program 5}
    (hD : ∀ (q : Fin 5) (a : Fin 2) z, D q.val a.val = z + 1 → ∃ m, tb.get (q, a) = some m ∧ m.state.val = z / 4 ∧ m.write.val = z/2%2 ∧ m.left = decide (z % 2 = 0))
    {l N p rl rr : ℕ} (hE : ∀ x w y, E x w y → x < N ∧ y < N ∧ w < 2^l) (hp : p < l) (hl0 : E rl 0 rl) (hr0 : E rr 0 rr)
    (h0 : Good D E ND rl rr 0 0 p 0 (l - 1 - p) 0)
    (h1 : ∀ q P K z w, ND q 0 P K → E z w P → Good D E ND K z q (w%2) 0 0 (l-1) (w/2))
    (h2 : ∀ q P K z w, ND q 1 P K → E z w P → Good D E ND z K q (w%2) (l-1) (w/2) 0 0) : TabReg tb := by
  classical
  have two : (0:ℕ) < 2^l := Nat.two_pow_pos l
  have hN1 := (hE _ _ _ hl0).1
  have hN2 := (hE _ _ _ hr0).1
  refine ⟨Set (Cell N l), Set (Cell N l), inferInstance, inferInstance, far E rl, far E rr, st E, st E,
    fun q a X Y => ∃ n ∈ X, ∃ n' ∈ Y, n.2.1.val + 1 + n'.2.1.val = l ∧ n.2.2.val < 2^n.2.1.val ∧ n'.2.2.val < 2^n'.2.1.val ∧
      Good D E ND n.1 n'.1 q.val a.val n.2.1 n.2.2 n'.2.1 n'.2.2, far_fix hl0, far_fix hr0, ?_, ?_⟩
  · exact ⟨(⟨rl, hN1⟩, ⟨p, hp⟩, ⟨0, two⟩), ⟨0, rfl, rfl⟩, (⟨rr, hN2⟩, ⟨l-1-p, by omega⟩, ⟨0, two⟩), ⟨0, rfl, rfl⟩,
      by simp only; omega, Nat.two_pow_pos _, Nat.two_pow_pos _, h0⟩
  rintro q a X Y ⟨⟨⟨x, hx⟩, ⟨k, hk⟩, ⟨u, hu⟩⟩, hX, ⟨⟨y, hy⟩, ⟨m, hm⟩, ⟨v, hv⟩⟩, hY, hkm, hu', hv', hG⟩
  simp only at hkm hu' hv' hG
  -- the two ways to read one more cell off a half tape
  have mod2 : ∀ (b : Fin 2) n, (2 * n + b.val) % 2 = b.val := fun b n => by have := b.isLt; omega
  have div2 : ∀ (b : Fin 2) n, (2 * n + b.val) / 2 = n := fun b n => by have := b.isLt; omega
  have pw : ∀ i n t, n < 2^i → t < 2 → 2 * n + t < 2^(i+1) := fun i n t h h' => by rw [Nat.pow_succ]; omega
  have ple : ∀ i j, i ≤ j → 2^i ≤ 2^j := fun i j h => Nat.pow_le_pow_right (by decide) h
  have fin2 : ∀ (b : Fin 2) t, b.val = t % 2 → ∀ c : Fin 2, c.val = t % 2 → c = b := fun b t h c h' => Fin.ext (h'.trans h.symm)
  generalize hqv : q.val = qv at hG
  generalize hav : a.val = av at hG
  cases hG with
  | @ri _ _ _ _ m _ z hz hd h =>
    subst hqv hav
    obtain ⟨M, hM, hs, hw, hle⟩ := hD q a z hz
    refine ⟨M, hM, Or.inl ⟨by rw [hle]; simp [hd], ?_⟩⟩
    rintro a' Y' rfl
    obtain ⟨⟨⟨y1, hy1⟩, ⟨m1, hm1⟩, ⟨v1, hv1⟩⟩, hY1, hc⟩ := hY
    rcases hc with ⟨e1, e2, e3⟩ | ⟨_, e2, _⟩
    · simp only [Fin.mk.injEq] at e1 e2 e3
      subst e2 e3
      have hb : 2 * u + z/2%2 < 2^(k+1) := pw _ _ _ hu' (Nat.mod_lt _ (by decide))
      refine ⟨(⟨x, hx⟩, ⟨k+1, by omega⟩, ⟨2*u + z/2%2, hb.trans_le (ple _ _ (by omega))⟩), ⟨_, hX, Or.inl ⟨rfl, rfl, by simp [hw]⟩⟩,
        _, hY1, by simp only; omega, hb, ?_, ?_⟩
      · simp only; rw [show m1 = m by omega]; rw [Nat.pow_succ] at hv'; omega
      · simp only [hs]; rw [mod2, div2] at h; rw [show m1 = m by omega]; exact h
    · simp only at e2; omega
  | @ro _ _ _ _ _ z x' hz hd he hn =>
    subst hqv hav
    obtain ⟨M, hM, hs, hw, hle⟩ := hD q a z hz
    refine ⟨M, hM, Or.inl ⟨by rw [hle]; simp [hd], ?_⟩⟩
    rintro a' Y' rfl
    obtain ⟨⟨⟨y1, hy1⟩, ⟨m1, hm1⟩, ⟨v1, hv1⟩⟩, hY1, hc⟩ := hY
    rcases hc with ⟨e1, _, _⟩ | ⟨e0, _, _, e⟩
    · simp only at e1; omega
    · simp only at e0 e
      have hw' := (hE _ _ _ e).2.2
      have := h1 _ _ _ _ _ hn e
      rw [mod2, div2] at this
      refine ⟨(⟨x', (hE _ _ _ he).2.1⟩, ⟨0, by omega⟩, ⟨0, two⟩), ⟨_, hX, Or.inr ⟨by simp only; omega, rfl, rfl, by simpa [hw] using he⟩⟩,
        _, hY1, by simp only; omega, Nat.two_pow_pos _, ?_, ?_⟩
      · simp only
        have : l = m1 + 1 := e0.symm
        rw [this, Nat.pow_succ] at hw'; omega
      · simp only [hs]; rw [show m1 = l - 1 by omega]; exact this
  | @li _ _ k _ _ _ z hz hd h =>
    subst hqv hav
    obtain ⟨M, hM, hs, hw, hle⟩ := hD q a z hz
    refine ⟨M, hM, Or.inr ⟨by rw [hle]; simp [hd], ?_⟩⟩
    rintro a' X' rfl
    obtain ⟨⟨⟨x1, hx1⟩, ⟨k1, hk1⟩, ⟨u1, hu1⟩⟩, hX1, hc⟩ := hX
    rcases hc with ⟨e1, e2, e3⟩ | ⟨_, e2, _⟩
    · simp only [Fin.mk.injEq] at e1 e2 e3
      subst e2 e3
      have hb : 2 * v + z/2%2 < 2^(m+1) := pw _ _ _ hv' (Nat.mod_lt _ (by decide))
      refine ⟨_, hX1, (⟨y, hy⟩, ⟨m+1, by omega⟩, ⟨2*v + z/2%2, hb.trans_le (ple _ _ (by omega))⟩), ⟨_, hY, Or.inl ⟨rfl, rfl, by simp [hw]⟩⟩,
        by simp only; omega, ?_, hb, ?_⟩
      · simp only; rw [show k1 = k by omega]; rw [Nat.pow_succ] at hu'; omega
      · simp only [hs]; rw [mod2, div2] at h; rw [show k1 = k by omega]; exact h
    · simp only at e2; omega
  | @lo _ _ _ _ _ z y' hz hd he hn =>
    subst hqv hav
    obtain ⟨M, hM, hs, hw, hle⟩ := hD q a z hz
    refine ⟨M, hM, Or.inr ⟨by rw [hle]; simp [hd], ?_⟩⟩
    rintro a' X' rfl
    obtain ⟨⟨⟨x1, hx1⟩, ⟨k1, hk1⟩, ⟨u1, hu1⟩⟩, hX1, hc⟩ := hX
    rcases hc with ⟨e1, _, _⟩ | ⟨e0, _, _, e⟩
    · simp only at e1; omega
    · simp only at e0 e
      have hw' := (hE _ _ _ e).2.2
      have := h2 _ _ _ _ _ hn e
      rw [mod2, div2] at this
      refine ⟨_, hX1, (⟨y', (hE _ _ _ he).2.1⟩, ⟨0, by omega⟩, ⟨0, two⟩), ⟨_, hY, Or.inr ⟨by simp only; omega, rfl, rfl, by simpa [hw] using he⟩⟩,
        by simp only; omega, ?_, Nat.two_pow_pos _, ?_⟩
      · simp only
        have : l = k1 + 1 := e0.symm
        rw [this, Nat.pow_succ] at hw'; omega
      · simp only [hs]; rw [show k1 = l - 1 by omega]; exact this

end BlkClo

/-! The kernel check for block closures on packed numbers, and its soundness. -/

namespace BlkClo
open BeaverBound

/-- evaluate `x` before it is used -/
noncomputable def frc {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun n _ => f (Nat.succ n)) x

/-- entry `i` of an array of `W`-bit numbers -/
theorem frc_eq {α : Type} (x : ℕ) (f : ℕ → α) : frc x f = f x := by cases x <;> rfl

/-- 64 entries of a packed array; the kernel computes each row once -/
def rowA (A W r : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul (Nat.mul 64 W) r)) (Nat.sub (Nat.pow 2 (Nat.mul 64 W)) 1)
noncomputable def fld (A W i : ℕ) : ℕ := frc (Nat.div i 64) fun r => frc (Nat.mod i 64) fun k =>
  Nat.land (Nat.shiftRight (rowA A W r) (Nat.mul W k)) (Nat.sub (Nat.pow 2 W) 1)

theorem fld_lt (A W i : ℕ) : fld A W i < 2^W := by
  unfold fld
  rw [frc_eq, frc_eq]
  have h : ∀ x, Nat.land x (Nat.sub (Nat.pow 2 W) 1) < 2^W := by
    intro x
    have h : Nat.land x (Nat.sub (Nat.pow 2 W) 1) = x &&& (2^W - 1) := rfl
    rw [h, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos W)
  exact h _

/-- digit of a table: 0 = missing, else 1 + 4 * next + 2 * write + (1 = right) -/
def dg (c q a : ℕ) : ℕ := Nat.mod (Nat.div c (Nat.pow 21 (Nat.add (Nat.mul 2 q) a))) 21

/-- run inside a block; result 16 * block + 2 * state + side, or 15 -/
noncomputable def run (c F : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (fun _ _ _ _ _ _ => 15) (fun _ ih q a k u m v =>
    Nat.rec 15 (fun z _ => bif Nat.beq (Nat.mod z 2) 1
      then Nat.rec (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 2 u) (Nat.mod (Nat.div z 2) 2))) (Nat.mul 2 (Nat.div z 4)))
        (fun m' _ => frc (Nat.div z 4) fun q' => frc (Nat.mod v 2) fun a' => frc (Nat.add (Nat.mul 2 u) (Nat.mod (Nat.div z 2) 2)) fun u' =>
          frc (Nat.div v 2) fun v' => ih q' a' (Nat.succ k) u' m' v') m
      else Nat.rec (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 2 v) (Nat.mod (Nat.div z 2) 2))) (Nat.succ (Nat.mul 2 (Nat.div z 4))))
        (fun k' _ => frc (Nat.div z 4) fun q' => frc (Nat.mod u 2) fun a' => frc (Nat.add (Nat.mul 2 v) (Nat.mod (Nat.div z 2) 2)) fun v' =>
          frc (Nat.div u 2) fun u' => ih q' a' k' u' (Nat.succ m) v') k) (dg c q a)) F

structure Dat where
  /-- block length minus 1, start cell -/
  l1 : ℕ
  p : ℕ
  /-- bits per node number, bits per hint -/
  B : ℕ
  H : ℕ
  /-- edges: target + 2^B * (source + 2^B * block), `2B + l` bits each; a node is the number of its first edge -/
  E : ℕ
  nE : ℕ
  /-- macro nodes: 2 * state + side + 16 * (popped + 2^B * kept) -/
  N : ℕ
  nN : ℕ
  /-- right root, start hint, fuel -/
  rr : ℕ
  s0 : ℕ
  fu : ℕ
  hs : List (List ℕ)

noncomputable def Dat.ed (d : Dat) (e : ℕ) : ℕ := fld d.E (Nat.add (Nat.mul 2 d.B) (Nat.succ d.l1)) e
noncomputable def Dat.nd (d : Dat) (j : ℕ) : ℕ := fld d.N (Nat.add 4 (Nat.mul 2 d.B)) j

/-- target, source and block of edge `e`; values that the kernel computes once per literal -/
noncomputable def tgv (d : Dat) (e : ℕ) : ℕ := Nat.mod (d.ed e) (Nat.pow 2 d.B)
noncomputable def srv (d : Dat) (e : ℕ) : ℕ := Nat.mod (Nat.div (d.ed e) (Nat.pow 2 d.B)) (Nat.pow 2 d.B)
noncomputable def lbv (d : Dat) (e : ℕ) : ℕ := Nat.div (Nat.div (d.ed e) (Nat.pow 2 d.B)) (Nat.pow 2 d.B)

noncomputable def ent (c : ℕ) (d : Dat) (cs w : ℕ) : ℕ :=
  bif Nat.beq (Nat.mod cs 2) 0 then frc (Nat.div cs 2) fun q => run c d.fu q (Nat.mod w 2) 0 0 d.l1 (Nat.div w 2)
  else frc (Nat.div cs 2) fun q => run c d.fu q (Nat.mod w 2) d.l1 (Nat.div w 2) 0 0
/-- result of the run for the pair (`cs` = 2 * state + side, edge `e`) -/
noncomputable def rsv (c : ℕ) (d : Dat) (cs e : ℕ) : ℕ := frc (lbv d e) (ent c d cs)
noncomputable def smv (c : ℕ) (d : Dat) (cs e : ℕ) : Bool := Nat.beq (Nat.mod (rsv c d cs e) 2) (Nat.mod cs 2)

/-- push along edge `e` from node `x` with the block of `r`; the macro node is number `j` -/
noncomputable def psh (d : Dat) (r x P j e : ℕ) : Bool :=
  bif Nat.beq (srv d e) x then bif Nat.beq (lbv d e) (Nat.div r 16) then
    bif Nat.beq (d.nd j) (Nat.add (Nat.mod r 16) (Nat.mul 16 (Nat.add P (Nat.mul (Nat.pow 2 d.B) (tgv d e)))))
      then bif Nat.ble (Nat.succ e) d.nE then Nat.ble (Nat.succ j) d.nN else false else false else false else false

noncomputable def pop (c : ℕ) (d : Dat) (cs P K F : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih e h => bif Nat.beq (tgv d e) P then
    bif frc (Nat.mod h (Nat.pow 2 d.H)) (psh d (rsv c d cs e) (bif smv c d cs e then K else srv d e) (bif smv c d cs e then srv d e else K)
        (Nat.mod (Nat.div h (Nat.pow 2 d.H)) (Nat.pow 2 d.H)))
      then frc (Nat.succ e) fun e' => frc (Nat.div h (Nat.pow 2 (Nat.mul 2 d.H))) fun h' => ih e' h' else false
    else true) F

noncomputable def nodeOk (c : ℕ) (d : Dat) (j h : ℕ) : Bool :=
  frc (Nat.mod (d.nd j) 16) fun cs => bif Nat.ble (Nat.succ cs) 10 then
    frc (Nat.mod (Nat.div (d.nd j) 16) (Nat.pow 2 d.B)) fun P => pop c d cs P (Nat.div (Nat.div (d.nd j) 16) (Nat.pow 2 d.B)) d.nE P h else false

noncomputable def row (c : ℕ) (d : Dat) (k : ℕ → Bool) (hs : List ℕ) : ℕ → Bool :=
  List.rec (fun j => k j) (fun h _ ih j => bif nodeOk c d j h then frc (Nat.succ j) ih else false) hs
noncomputable def rows (c : ℕ) (d : Dat) (stop : ℕ) (hs : List (List ℕ)) : ℕ → Bool :=
  List.rec (fun j => Nat.ble stop j) (fun h _ ih j => row c d ih h j) hs

/-- the edges into one node stand together, and the first one has the number of the node -/
noncomputable def ctg (d : Dat) (n : ℕ) : Bool :=
  Nat.rec true (fun e ih => bif frc (tgv d e) fun y => bif Nat.beq y e then true else
    bif Nat.ble 1 e then Nat.beq (tgv d (Nat.sub e 1)) y else false then ih else false) n

/-- everything except the macro nodes -/
noncomputable def hdr (c : ℕ) (d : Dat) : Bool :=
  bif Nat.ble d.p d.l1 then bif Nat.ble 1 d.nE then bif Nat.beq (d.ed 0) 0 then
  bif Nat.ble (Nat.succ d.rr) d.nE then bif Nat.ble (Nat.succ d.rr) (Nat.pow 2 d.B) then bif Nat.beq (d.ed d.rr) (Nat.add d.rr (Nat.mul (Nat.pow 2 d.B) d.rr)) then
  bif ctg d d.nE then
  bif frc (run c d.fu 0 0 d.p 0 (Nat.sub d.l1 d.p) 0) fun r => bif Nat.ble (Nat.succ (Nat.mod r 16)) 10 then
      bif Nat.beq (Nat.mod r 2) 0 then psh d r 0 d.rr (Nat.div d.s0 (Nat.pow 2 d.H)) (Nat.mod d.s0 (Nat.pow 2 d.H))
      else psh d r d.rr 0 (Nat.div d.s0 (Nat.pow 2 d.H)) (Nat.mod d.s0 (Nat.pow 2 d.H)) else false
  then true else false else false else false else false else false else false else false else false


noncomputable def chk (c : ℕ) (d : Dat) : Bool := bif hdr c d then rows c d d.nN d.hs 0 else false

/- Soundness -/

section
variable {c : ℕ} {d : Dat}

def Dat.Ed (d : Dat) (x w y : ℕ) : Prop := ∃ e < d.nE, y = tgv d e ∧ x = srv d e ∧ w = lbv d e
def Dat.Nd (d : Dat) (q s P K : ℕ) : Prop :=
  ∃ j < d.nN, q = d.nd j % 16 / 2 ∧ s = d.nd j % 2 ∧ P = d.nd j / 16 % 2^d.B ∧ K = d.nd j / 16 / 2^d.B

theorem run_sound {x y : ℕ} : ∀ F q a k u m v r, run c F q a k u m v = r → r % 16 < 10 →
    (r % 2 = 0 → ∃ x', d.Ed x (r/16) x' ∧ d.Nd (r%16/2) 0 y x') → (r % 2 = 1 → ∃ y', d.Ed y (r/16) y' ∧ d.Nd (r%16/2) 1 x y') →
    Good (dg c) d.Ed d.Nd x y q a k u m v := by
  intro F
  induction F with
  | zero => intro q a k u m v r h hr; have h : 15 = r := h; omega
  | succ F ih =>
    intro q a k u m v r h hr h0 h1
    cases hz : dg c q a with
    | zero =>
      have h : Nat.rec 15 _ (dg c q a) = r := h
      rw [hz] at h; have h : 15 = r := h; omega
    | succ z =>
      have hz20 : z < 20 := by have : dg c q a < 21 := Nat.mod_lt _ (by decide); omega
      have h : Nat.rec 15 _ (dg c q a) = r := h
      rw [hz] at h
      have h : (bif Nat.beq (z % 2) 1 then _ else _) = r := h
      by_cases hd : z % 2 = 1
      · rw [show Nat.beq (z % 2) 1 = true by rw [hd]; rfl] at h
        simp only [cond_true] at h
        cases m with
        | zero =>
          have h : 16 * (2*u + z/2%2) + 2 * (z/4) = r := h
          obtain ⟨x', e, n⟩ := h0 (by omega)
          rw [show r / 16 = 2*u + z/2%2 by omega] at e
          rw [show r % 16 / 2 = z / 4 by omega] at n
          exact Good.ro hz hd e n
        | succ m =>
          have h : (frc (z/4) fun q' => frc (v%2) fun a' => frc (2*u + z/2%2) fun u' => frc (v/2) fun v' => run c F q' a' (k+1) u' m v') = r := h
          rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
          exact Good.ri hz hd (ih _ _ _ _ _ _ r h hr h0 h1)
      · have hd : z % 2 = 0 := by omega
        rw [show Nat.beq (z % 2) 1 = false by rw [hd]; rfl] at h
        simp only [cond_false] at h
        cases k with
        | zero =>
          have h : 16 * (2*v + z/2%2) + (2 * (z/4) + 1) = r := h
          obtain ⟨x', e, n⟩ := h1 (by omega)
          rw [show r / 16 = 2*v + z/2%2 by omega] at e
          rw [show r % 16 / 2 = z / 4 by omega] at n
          exact Good.lo hz hd e n
        | succ k =>
          have h : (frc (z/4) fun q' => frc (u%2) fun a' => frc (2*v + z/2%2) fun v' => frc (u/2) fun u' => run c F q' a' k u' (m+1) v') = r := h
          rw [frc_eq, frc_eq, frc_eq, frc_eq] at h
          exact Good.li hz hd (ih _ _ _ _ _ _ r h hr h0 h1)

theorem ite2 {a b : Bool} (h : (bif a then b else false) = true) : a = true ∧ b = true := by cases a <;> simp_all

theorem psh_sound {r x P j e : ℕ} (hP : P < 2^d.B) (h : psh d r x P j e = true) :
    ∃ y, d.Ed x (r/16) y ∧ d.Nd (r%16/2) (r%2) P y ∧ ∃ j < d.nN, r % 16 = d.nd j % 16 := by
  unfold psh at h
  obtain ⟨h0, h⟩ := ite2 h
  obtain ⟨h1, h⟩ := ite2 h
  obtain ⟨h2, h⟩ := ite2 h
  obtain ⟨h3, h4⟩ := ite2 h
  have h0 : srv d e = x := Nat.eq_of_beq_eq_true h0
  have h1 : lbv d e = r / 16 := Nat.eq_of_beq_eq_true h1
  have h2 : d.nd j = r % 16 + 16 * (P + 2^d.B * tgv d e) := Nat.eq_of_beq_eq_true h2
  have h3 : e < d.nE := Nat.le_of_ble_eq_true h3
  have h4 : j < d.nN := Nat.le_of_ble_eq_true h4
  have pB := Nat.two_pow_pos d.B
  have k1 : d.nd j % 16 = r % 16 := by omega
  have k2 : d.nd j / 16 = P + 2^d.B * tgv d e := by omega
  refine ⟨tgv d e, ⟨e, h3, rfl, h0.symm, h1.symm⟩, ⟨j, h4, by rw [k1], by omega, ?_, ?_⟩, j, h4, k1.symm⟩
  · rw [k2, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hP]
  · rw [k2, Nat.add_mul_div_left _ _ pB, Nat.div_eq_of_lt hP, Nat.zero_add]

theorem ctg_spec : ∀ n, ctg d n = true → ∀ e < n, tgv d e ≤ e ∧ ∀ i, tgv d e ≤ i → i ≤ e → tgv d i = tgv d e := by
  intro n
  induction n with
  | zero => intro _ e he; omega
  | succ n ih =>
    intro h
    obtain ⟨h1, h2⟩ := ite2 (show (bif _ then ctg d n else false) = true from h)
    rw [frc_eq] at h1
    have ih := ih h2
    intro e he
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with he | rfl
    · exact ih e he
    · have h1 : (bif Nat.beq (tgv d e) e then true else bif Nat.ble 1 e then Nat.beq (tgv d (e-1)) (tgv d e) else false) = true := h1
      cases hb : Nat.beq (tgv d e) e with
      | true =>
        have hb := Nat.eq_of_beq_eq_true hb
        exact ⟨hb.le, fun i h1 h2 => by rw [show i = e by omega]⟩
      | false =>
        rw [hb] at h1
        obtain ⟨h3, h4⟩ := ite2 h1
        have h3 : 1 ≤ e := Nat.le_of_ble_eq_true h3
        have h4 := Nat.eq_of_beq_eq_true h4
        obtain ⟨a1, a2⟩ := ih (e-1) (by omega)
        rw [h4] at a1 a2
        refine ⟨by omega, fun i h1 h2 => ?_⟩
        rcases Nat.lt_or_ge i e with h | h
        · exact a2 i h1 (by omega)
        · rw [show i = e by omega]

theorem pop_succ (cs P K F e h : ℕ) : pop c d cs P K (F+1) e h = bif Nat.beq (tgv d e) P then
    bif frc (Nat.mod h (Nat.pow 2 d.H)) (psh d (rsv c d cs e) (bif smv c d cs e then K else srv d e) (bif smv c d cs e then srv d e else K)
        (Nat.mod (Nat.div h (Nat.pow 2 d.H)) (Nat.pow 2 d.H)))
      then frc (Nat.succ e) fun e' => frc (Nat.div h (Nat.pow 2 (Nat.mul 2 d.H))) fun h' => pop c d cs P K F e' h' else false
    else true := rfl

theorem pop_sound {cs P K : ℕ} : ∀ F e h, pop c d cs P K F e h = true → ∀ e', e ≤ e' → (∀ i, e ≤ i → i ≤ e' → tgv d i = P) →
    ∃ j1 e1, psh d (rsv c d cs e') (bif smv c d cs e' then K else srv d e') (bif smv c d cs e' then srv d e' else K) j1 e1 = true := by
  intro F
  induction F with
  | zero => intro e h H; exact absurd (show false = true from H) (by decide)
  | succ F ih =>
    intro e h H e' he hi
    rw [pop_succ, show Nat.beq (tgv d e) P = true by rw [hi e le_rfl he]; exact Nat.beq_refl P] at H
    obtain ⟨h1, h2⟩ := ite2 (show (bif _ then _ else false) = true from H)
    rw [frc_eq] at h1
    rw [frc_eq, frc_eq] at h2
    rcases Nat.eq_or_lt_of_le he with rfl | hlt
    · exact ⟨_, _, h1⟩
    · exact ih _ _ h2 e' hlt fun i h3 h4 => hi i (Nat.le_of_succ_le h3) h4

theorem row_spec {k : ℕ → Bool} : ∀ hs j, row c d k hs j = true → ∃ j', j ≤ j' ∧ k j' = true ∧ ∀ i, j ≤ i → i < j' → ∃ h, nodeOk c d i h = true := by
  intro hs
  induction hs with
  | nil => intro j h; exact ⟨j, le_rfl, h, fun i _ _ => by omega⟩
  | cons h hs ih =>
    intro j H
    obtain ⟨h1, h2⟩ := ite2 (show (bif nodeOk c d j h then frc (Nat.succ j) (row c d k hs) else false) = true from H)
    rw [frc_eq] at h2
    obtain ⟨j', a1, a2, a3⟩ := ih _ h2
    refine ⟨j', by omega, a2, fun i h3 h4 => ?_⟩
    rcases Nat.eq_or_lt_of_le h3 with rfl | h5
    · exact ⟨h, h1⟩
    · exact a3 i h5 h4

theorem rows_spec {stop : ℕ} : ∀ hs j, rows c d stop hs j = true → ∀ i, j ≤ i → i < stop → ∃ h, nodeOk c d i h = true := by
  intro hs
  induction hs with
  | nil => intro j h i h1 h2; have : stop ≤ j := Nat.le_of_ble_eq_true h; omega
  | cons h hs ih =>
    intro j H i h1 h2
    obtain ⟨j', a1, a2, a3⟩ := row_spec h j (show row c d (rows c d stop hs) h j = true from H)
    rcases Nat.lt_or_ge i j' with h3 | h3
    · exact a3 i h1 h3
    · exact ih _ a2 i h3 h2

theorem nd_lt (j : ℕ) : d.nd j / 16 / 2^d.B < 2^d.B := by
  have h : d.nd j < 2^(4 + 2*d.B) := fld_lt _ _ _
  rw [show 4 + 2*d.B = 4 + (d.B + d.B) by omega, Nat.pow_add, Nat.pow_add] at h
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_assoc]; exact h)

theorem ent_eq {q s w cs : ℕ} (hq : q = cs / 2) (hs : s = cs % 2) :
    (s = 0 → run c d.fu q (w%2) 0 0 d.l1 (w/2) = ent c d cs w) ∧ (s = 1 → run c d.fu q (w%2) d.l1 (w/2) 0 0 = ent c d cs w) := by
  subst hq hs
  constructor
  · intro h
    have e : ent c d cs w = bif Nat.beq (cs % 2) 0 then _ else _ := rfl
    rw [e, h, frc_eq, frc_eq]; rfl
  · intro h
    have e : ent c d cs w = bif Nat.beq (cs % 2) 0 then _ else _ := rfl
    rw [e, h, frc_eq, frc_eq]; rfl

theorem nodeOk_sound (H : ∀ i < d.nN, ∃ h, nodeOk c d i h = true) (hC : ctg d d.nE = true) {q s P K z w : ℕ} (hn : d.Nd q s P K)
    (he : d.Ed z w P) : ∃ r, (s = 0 → run c d.fu q (w%2) 0 0 d.l1 (w/2) = r) ∧ (s = 1 → run c d.fu q (w%2) d.l1 (w/2) 0 0 = r) ∧ r % 16 < 10 ∧
      if r % 2 = s then (∃ y, d.Ed K (r/16) y ∧ d.Nd (r%16/2) (r%2) z y) else ∃ y, d.Ed z (r/16) y ∧ d.Nd (r%16/2) (r%2) K y := by
  obtain ⟨j, hj, rfl, rfl, rfl, rfl⟩ := hn
  obtain ⟨e, he, hP, rfl, rfl⟩ := he
  have low : ∀ i < d.nN, d.nd i % 16 < 10 := by
    intro i hi
    obtain ⟨h, h0⟩ := H i hi
    unfold nodeOk at h0
    rw [frc_eq] at h0
    exact Nat.le_of_ble_eq_true (ite2 h0).1
  obtain ⟨h, h0⟩ := H j hj
  unfold nodeOk at h0
  rw [frc_eq] at h0
  have h1 := (ite2 h0).2
  rw [frc_eq] at h1
  obtain ⟨a1, a2⟩ := ctg_spec _ hC e he
  rw [← hP] at a1 a2
  obtain ⟨j1, e1, h2⟩ := pop_sound _ _ _ h1 e a1 a2
  have pB := Nat.two_pow_pos d.B
  have b1 : srv d e < 2^d.B := Nat.mod_lt _ pB
  have b2 := nd_lt (d := d) j
  have hr : rsv c d (Nat.mod (d.nd j) 16) e = ent c d (d.nd j % 16) (lbv d e) := frc_eq _ _
  obtain ⟨g1, g2⟩ := ent_eq (c := c) (d := d) (w := lbv d e) (cs := d.nd j % 16) (s := d.nd j % 2) rfl (by omega)
  refine ⟨_, g1, g2, ?_⟩
  have hs : smv c d (Nat.mod (d.nd j) 16) e = Nat.beq (ent c d (d.nd j % 16) (lbv d e) % 2) (d.nd j % 2) := by
    unfold smv
    rw [hr]
    have : Nat.mod (Nat.mod (d.nd j) 16) 2 = d.nd j % 2 := by change d.nd j % 16 % 2 = _; omega
    rw [this]; rfl
  rw [hs, hr] at h2
  generalize ent c d (d.nd j % 16) (lbv d e) = r at h2 ⊢
  by_cases hs : r % 2 = d.nd j % 2
  · rw [show Nat.beq (r % 2) (d.nd j % 2) = true by rw [hs]; exact Nat.beq_refl _] at h2
    obtain ⟨y, y1, y2, i, y3, y4⟩ := psh_sound b1 h2
    rw [if_pos hs]
    exact ⟨by rw [y4]; exact low i y3, y, y1, y2⟩
  · rw [show Nat.beq (r % 2) (d.nd j % 2) = false from Bool.eq_false_iff.mpr fun h => hs (Nat.eq_of_beq_eq_true h)] at h2
    obtain ⟨y, y1, y2, i, y3, y4⟩ := psh_sound b2 h2
    rw [if_neg hs]
    exact ⟨by rw [y4]; exact low i y3, y, y1, y2⟩

end

/-- the table `tb` has at least the entries of the code `c` -/
def Fits (c : ℕ) (tb : Program 5) : Prop := ∀ (q : Fin 5) (a : Fin 2) z, dg c q.val a.val = z + 1 →
  ∃ m, tb.get (q, a) = some m ∧ m.state.val = z / 4 ∧ m.write.val = z/2%2 ∧ m.left = decide (z % 2 = 0)

theorem hdr_sound {c : ℕ} {d : Dat} (h : hdr c d = true) (H : ∀ i < d.nN, ∃ h, nodeOk c d i h = true) {tb : Program 5} (hc : Fits c tb) :
    TabReg tb := by
  unfold hdr at h
  obtain ⟨h1, h⟩ := ite2 h
  obtain ⟨h2, h⟩ := ite2 h
  obtain ⟨h3, h⟩ := ite2 h
  obtain ⟨h4, h⟩ := ite2 h
  obtain ⟨h9, h⟩ := ite2 h
  obtain ⟨h5, h⟩ := ite2 h
  obtain ⟨h6, h⟩ := ite2 h
  obtain ⟨h7, _⟩ := ite2 h
  have h1 : d.p ≤ d.l1 := Nat.le_of_ble_eq_true h1
  have h2 : 0 < d.nE := Nat.le_of_ble_eq_true h2
  have h3 : d.ed 0 = 0 := Nat.eq_of_beq_eq_true h3
  have h4 : d.rr < d.nE := Nat.le_of_ble_eq_true h4
  have h5 : d.ed d.rr = d.rr + 2^d.B * d.rr := Nat.eq_of_beq_eq_true h5
  have pB := Nat.two_pow_pos d.B
  have hr : d.rr < 2^d.B := Nat.le_of_ble_eq_true h9
  rw [frc_eq] at h7
  obtain ⟨g1, g2⟩ := ite2 h7
  have g1 : run c d.fu 0 0 d.p 0 (d.l1 - d.p) 0 % 16 < 10 := Nat.le_of_ble_eq_true g1
  have g2 : (bif Nat.beq (run c d.fu 0 0 d.p 0 (d.l1 - d.p) 0 % 2) 0
    then psh d (run c d.fu 0 0 d.p 0 (d.l1 - d.p) 0) 0 d.rr (d.s0 / 2^d.H) (d.s0 % 2^d.H)
    else psh d (run c d.fu 0 0 d.p 0 (d.l1 - d.p) 0) d.rr 0 (d.s0 / 2^d.H) (d.s0 % 2^d.H)) = true := g2
  refine tabReg_of_blocks (D := dg c) (E := d.Ed) (ND := d.Nd) (l := d.l1 + 1) (N := 2^d.B) (p := d.p) (rl := 0) (rr := d.rr) hc ?_ (by omega) ?_ ?_ ?_ ?_ ?_
  · rintro x w y ⟨e, _, rfl, rfl, rfl⟩
    refine ⟨Nat.mod_lt _ pB, Nat.mod_lt _ pB, ?_⟩
    have h : d.ed e < 2^(2*d.B + (d.l1+1)) := fld_lt _ _ _
    rw [show 2*d.B + (d.l1+1) = d.B + d.B + (d.l1+1) by omega, Nat.pow_add, Nat.pow_add] at h
    change d.ed e / 2^d.B / 2^d.B < _
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul h
  · exact ⟨0, h2, by unfold tgv; rw [h3]; exact (Nat.zero_mod _).symm, by unfold srv; rw [h3]; exact ((congrArg (· % _) (Nat.zero_div _)).trans (Nat.zero_mod _)).symm,
      by unfold lbv; rw [h3]; exact ((congrArg (· / _) (Nat.zero_div _)).trans (Nat.zero_div _)).symm⟩
  · refine ⟨d.rr, h4, ?_, ?_, ?_⟩
    · change _ = d.ed d.rr % 2^d.B
      rw [h5, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · change _ = d.ed d.rr / 2^d.B % 2^d.B
      rw [h5, Nat.add_mul_div_left _ _ pB, Nat.div_eq_of_lt hr, Nat.zero_add, Nat.mod_eq_of_lt hr]
    · change _ = d.ed d.rr / 2^d.B / 2^d.B
      rw [h5, Nat.add_mul_div_left _ _ pB, Nat.div_eq_of_lt hr, Nat.zero_add, Nat.div_eq_of_lt hr]
  · rw [show d.l1 + 1 - 1 - d.p = d.l1 - d.p by omega]
    refine run_sound _ _ _ _ _ _ _ _ rfl g1 ?_ ?_
    · intro h
      rw [h] at g2
      obtain ⟨y, y1, y2, _⟩ := psh_sound hr (show psh d _ 0 d.rr _ _ = true from g2)
      rw [h] at y2
      exact ⟨y, y1, y2⟩
    · intro h
      rw [h] at g2
      obtain ⟨y, y1, y2, _⟩ := psh_sound pB (show psh d _ d.rr 0 _ _ = true from g2)
      rw [h] at y2
      exact ⟨y, y1, y2⟩
  · intro q P K z w hn he
    obtain ⟨r, r0, r1, r2, r3⟩ := nodeOk_sound H h6 hn he
    refine run_sound _ _ _ _ _ _ _ r (r0 rfl) r2 (fun h => ?_) (fun h => ?_)
    · rw [if_pos h, h] at r3; exact r3
    · rw [if_neg (by omega), h] at r3; exact r3
  · intro q P K z w hn he
    obtain ⟨r, r0, r1, r2, r3⟩ := nodeOk_sound H h6 hn he
    refine run_sound _ _ _ _ _ _ _ r (r1 rfl) r2 (fun h => ?_) (fun h => ?_)
    · rw [if_neg (by omega), h] at r3; exact r3
    · rw [if_pos h, h] at r3; exact r3

theorem chk_sound {c : ℕ} {d : Dat} (h : chk c d = true) {tb : Program 5} (hc : Fits c tb) : TabReg tb := by
  obtain ⟨h1, h2⟩ := ite2 (show (bif hdr c d then rows c d d.nN d.hs 0 else false) = true from h)
  exact hdr_sound h1 (fun i hi => rows_spec _ _ h2 i (Nat.zero_le _) hi) hc

end BlkClo

/-! Builds the closure data while the file is read. Nothing here needs a proof: `chk` tests the result. -/

namespace BlkClo.Hint

abbrev Tup := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List (List ℕ)

structure S where
  /-- hash-consed block words: parent, block, count, depth -/
  ids : Std.HashMap (ℕ × ℕ × ℕ) ℕ
  ls : Array (ℕ × ℕ × ℕ × ℕ)
  memo : Std.HashMap (ℕ × ℕ) (ℕ × ℕ × ℕ)
  /-- edges (side, source, block) -> target, and the edges into a node -/
  ed : Std.HashMap (ℕ × ℕ) ℕ
  inn : Std.HashMap ℕ (Array (ℕ × ℕ))
  nds : Array (ℕ × ℕ × ℕ × ℕ)
  ndi : Std.HashMap (ℕ × ℕ × ℕ) ℕ
  /-- macro nodes that pop a given node -/
  by_ : Std.HashMap ℕ (Array ℕ)
  wk : Array (ℕ × ℕ × ℕ)
  bad : Bool

def rn (tb : Array ℕ) (l : ℕ) (q p w : ℕ) : ℕ × ℕ × ℕ := Id.run do
  -- block as a number, cell p from the left is bit p
  let mut q := q; let mut p := p; let mut w := w
  for _ in [0:200000] do
    let a := (w >>> p) % 2
    let x := tb[2*q+a]!
    if x = 0 then return (0, 0, 2)
    let z := x - 1
    if a ≠ z/2%2 then w := w ^^^ (1 <<< p)
    q := z/4
    if z % 2 = 1 then
      if p + 1 = l then return (q, w, 0)
      p := p + 1
    else
      if p = 0 then return (q, w, 1)
      p := p - 1
  return (0, 0, 2)

def mk (s : S) (p w n : ℕ) : S × ℕ :=
  match s.ids[(p, w, n)]? with
  | some i => (s, i)
  | none => ({ s with ids := s.ids.insert (p, w, n) s.ls.size, ls := s.ls.push (p, w, n, (s.ls[p]!).2.2.2 + 1) }, s.ls.size)

def cut (s : S) (K x : ℕ) : S × ℕ := Id.run do
  if (s.ls[x]!).2.2.2 ≤ K then return (s, x)
  let mut r : List (ℕ × ℕ) := []
  let mut y := x
  for _ in [0:K] do
    let (p, w, n, _) := s.ls[y]!
    r := (w, n) :: r
    y := p
  let mut s := s
  y := 1
  for (w, n) in r do
    let (s', y') := mk s y w n
    s := s'; y := y'
  return (s, y)

/-- mode 1: the last `K` blocks; mode 0: runs of equal blocks, counted up to `T` and then with period `P`, the last `K` runs (0 = all) -/
def push (mode T K P : ℕ) (s : S) (x w : ℕ) : S × ℕ :=
  if x = 0 && w = 0 then (s, 0) else
  if mode = 1 then let (s, r) := mk s x w 1; cut s K r else
  let (p, w', n, _) := s.ls[x]!
  if x > 1 && w' = w then mk s p w (if n + 1 ≥ T + P then T else n + 1) else
  let (s, r) := mk s x w 1; if K = 0 then (s, r) else cut s K r

def addE (s : S) (sd x w y : ℕ) : S :=
  if s.ed.contains (2*x+sd, w) then s else
  let k := 2*y+sd
  let ws := (s.by_.getD k #[]).foldl (fun a n => a.push (n, x, w)) s.wk
  { s with ed := s.ed.insert (2*x+sd, w) y, inn := s.inn.insert k ((s.inn.getD k #[]).push (x, w)), wk := ws }

def addN (s : S) (q sd a b : ℕ) : S :=
  if s.ndi.contains (2*q+sd, a, b) then s else
  let k := if sd = 0 then 2*b+1 else 2*a
  let n := s.nds.size
  let ws := (s.inn.getD k #[]).foldl (fun r (x, w) => r.push (n, x, w)) s.wk
  { s with nds := s.nds.push (q, sd, a, b), ndi := s.ndi.insert (2*q+sd, a, b) n, by_ := s.by_.insert k ((s.by_.getD k #[]).push n), wk := ws }

def ent (tb : Array ℕ) (l : ℕ) (s : S) (q sd w : ℕ) : S × ℕ × ℕ × ℕ :=
  match s.memo[(2*q+sd, w)]? with
  | some r => (s, r)
  | none => let r := rn tb l q (if sd = 0 then 0 else l-1) w; ({ s with memo := s.memo.insert (2*q+sd, w) r }, r)

/-- the push of one transition: side, source node, block; and the macro node that follows for a given target -/
def out (s : S) (n x w : ℕ) (r : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  let (_, sd, a, b) := s.nds[n]!
  let (a, b) := if sd = 0 then (a, x) else (x, b)
  let _ := w
  if r.2.2 = 0 then (a, b) else (b, a)

def rev (l w : ℕ) : ℕ := Id.run do
  let mut r := 0
  for i in [0:l] do r := 2*r + (w >>> i) % 2
  return r

def build (c par : ℕ) : Tup := Id.run do
  let st := par % 100; let P := par / 100 % 10 + 1
  let mode := par / 1000 % 10; let K := par / 10000 % 100; let T := par / 1000000 % 10; let l := par / 10000000
  let tb : Array ℕ := (Array.range 10).map fun i => c / 21^i % 21
  let fail : Tup := (0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [])
  let mut s : S := ⟨{}, #[(0, 0, 0, 0), (1, 0, 0, 0)], {}, {}, {}, #[], {}, {}, #[], false⟩
  s := addE (addE s 0 0 0 0) 1 0 0 0
  let r0 := rn tb l 0 st 0
  if r0.2.2 = 2 then return fail
  let (s1, y0) := push mode T K P s 0 r0.2.1
  s := addE s1 r0.2.2 0 r0.2.1 y0
  s := if r0.2.2 = 0 then addN s r0.1 0 y0 0 else addN s r0.1 1 0 y0
  let mut i := 0
  while i < s.wk.size && i < 400000 do
    let (n, x, w) := s.wk[i]!
    i := i + 1
    let (q, sd, _, _) := s.nds[n]!
    let (s1, r) := ent tb l s q sd w
    if r.2.2 = 2 then return fail
    let (src, ot) := out s1 n x w r
    let (s2, y) := push mode T K P s1 src r.2.1
    s := addE s2 r.2.2 src r.2.1 y
    s := if r.2.2 = 0 then addN s r.1 0 y ot else addN s r.1 1 ot y
  -- numbering: the node (side, word) gets the number of its first edge
  let mut num : Std.HashMap ℕ ℕ := {}
  let mut es : Array (ℕ × ℕ × ℕ × ℕ) := #[]
  let mut pos : Std.HashMap (ℕ × ℕ) ℕ := {}
  for y in [0:s.ls.size] do
    for sd in [0:2] do
      match s.inn[2*y+sd]? with
      | none => pure ()
      | some a =>
        num := num.insert (2*y+sd) es.size
        for (x, w) in a do
          pos := pos.insert (2*x+sd, w) es.size
          es := es.push (y, sd, x, w)
  let nE := es.size
  let nN := s.nds.size
  let B := Nat.log2 nE + 1
  let H := max B (Nat.log2 nN + 1)
  let nu := fun k => num.getD k 0
  -- the left half reads a block with cell l-1 nearest, the right half with cell 0 nearest
  let lab := fun sd w => if sd = 0 then rev l w else w
  let W := 2*B + l
  let mut E := 0
  for e in [0:nE] do
    let (y, sd, x, w) := es[nE-1-e]!
    E := (E <<< W) + (nu (2*y+sd) + ((nu (2*x+sd) + (lab sd w <<< B)) <<< B))
  let mut N := 0
  for j in [0:nN] do
    let (q, sd, a, b) := s.nds[nN-1-j]!
    let (P, k) := if sd = 0 then (nu (2*b+1), nu (2*a)) else (nu (2*a), nu (2*b+1))
    N := (N <<< (4+2*B)) + (2*q + sd + 16 * (P + (k <<< B)))
  let hint := fun (s : S) (r : ℕ × ℕ × ℕ) (src ot : ℕ) =>
    let y := s.ed.getD (2*src+r.2.2, r.2.1) 0
    pos.getD (2*src+r.2.2, r.2.1) 0 + (s.ndi.getD (if r.2.2 = 0 then (2*r.1, y, ot) else (2*r.1+1, ot, y)) 0 <<< H)
  let mut hs : Array (List ℕ) := #[]
  let mut cur : Array ℕ := #[]
  for j in [0:nN] do
    let (q, sd, a, b) := s.nds[j]!
    let mut h := 0
    let mut sh := 0
    for (x, w) in s.inn.getD (if sd = 0 then 2*b+1 else 2*a) #[] do
      let (_, r) := ent tb l s q sd w
      let (src, ot) := out s j x w r
      h := h + (hint s r src ot <<< sh)
      sh := sh + 2*H
    cur := cur.push h
    if cur.size = 64 then
      hs := hs.push cur.toList
      cur := #[]
  hs := hs.push cur.toList
  return (l-1, st, B, H, E, nE, N, nN, nu 1, hint s r0 0 0, hs.toList)

def _root_.BlkClo.Dat.of (t : Tup) : Dat :=
  let (l1, p, B, H, E, nE, N, nN, rr, s0, hs) := t
  ⟨l1, p, B, H, E, nE, N, nN, rr, s0, 100000, hs⟩

end BlkClo.Hint

/-! Checks in one Boolean each: the side conditions are part of the check, so the generated text stays short. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

theorem okA_of_eq {x : AD} {c n : ℕ} (h1 : Nat.beq x.1 c = true) (h2 : Nat.beq x.2.1 n = true) (h : okA (c, n, x.2.2)) : okA x := by
  have e : x = (c, n, x.2.2) := Prod.ext (beq_eq h1) (Prod.ext (beq_eq h2) rfl)
  rw [e]; exact h

theorem lt_more {p : ℕ → Prop} {n : ℕ} (h : ∀ t < n, p t) (hn : p n) : ∀ t < n + 1, p t := by
  intro t ht
  rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h' | rfl
  · exact h t h'
  · exact hn

/-- All side conditions of the pair check that concern the two automata. -/
noncomputable def pairS (A B : ℕ) (f g : List ℕ) : Bool :=
  let β := ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g
  decide (0 < A) && decide (0 < B) && ((List.range 2).all fun a => (List.range A).all fun l => decide (β.fn a l < A)) &&
  ((List.range 2).all fun a => (List.range B).all fun r => decide (β.gn a r < B)) && decide (β.fn 0 0 = 0) && decide (β.gn 0 0 = 0)

theorem pairS_ok {A B : ℕ} {f g : List ℕ} (h : pairS A B f g = true) :
    0 < A ∧ 0 < B ∧ (∀ a < 2, ∀ l < A, (ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g).fn a l < A) ∧
    (∀ a < 2, ∀ r < B, (ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g).gn a r < B) ∧
    (ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g).fn 0 0 = 0 ∧
    (ArrHard.batchOf 0 0 0 0 false (List.range A) (List.range B) f g).gn 0 0 = 0 := by
  unfold pairS at h
  obtain ⟨h, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h4⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h, h3⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2,
    fun a ha l hl => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h3 a (List.mem_range.mpr ha)) l (List.mem_range.mpr hl)),
    fun a ha l hl => of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h4 a (List.mem_range.mpr ha)) l (List.mem_range.mpr hl)),
    of_decide_eq_true h5, of_decide_eq_true h6⟩

/-- The pair check for one class array. -/
noncomputable def pairB (x : AD) (m C n A B : ℕ) (LS RS f g : List ℕ) (S : List (List (List ℕ))) : Bool :=
  both (both (Nat.beq x.1 10) (Nat.beq x.2.1 n)) (both (both (Nat.ble 1 m) (both (Nat.ble C 96) (Nat.ble n (Nat.mul m C))))
    (both (both (decide (LS = List.range A)) (both (decide (RS = List.range B)) (pairS A B f g)))
      (Nat.beq ((ArrHard.batchOf x.2.2 m C n false LS RS f g).bad S) 0)))

open ArrHard PairLane FarPack in
theorem pairB_ok {x : AD} {m C n A B : ℕ} {LS RS f g : List ℕ} {S : List (List (List ℕ))} (h : pairB x m C n A B LS RS f g S = true) : okA x := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨hc, hn⟩ := both_true h1
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨m1, h1⟩ := both_true h1
  obtain ⟨m2, m3⟩ := both_true h1
  obtain ⟨h1, hbad⟩ := both_true h
  obtain ⟨l1, h1⟩ := both_true h1
  obtain ⟨l2, h2⟩ := both_true h1
  obtain rfl := of_decide_eq_true l1
  obtain rfl := of_decide_eq_true l2
  obtain ⟨hA, hB, hf, hg, hf₀, hg₀⟩ := pairS_ok h2
  refine okA_of_eq hc hn (okA_of_covered (covered_of (Nat.le_of_ble_eq_true m1) (Nat.le_of_ble_eq_true m2) (Nat.le_of_ble_eq_true m3) fun _ _ _ h =>
    Pair.sound (batchOf x.2.2 m C n false (List.range A) (List.range B) f g) hA hB (fun l hl => List.mem_range.mpr hl)
      (fun l hl => List.mem_range.mpr hl) List.length_range hf hg hf₀ hg₀ S
      (by rw [Nat.eq_of_beq_eq_true hbad, Nat.zero_testBit]) h))

/-- The check with an automaton per table for one class array. -/
noncomputable def mixB (x : AD) (m C n D W : ℕ) (mirror : Bool) (LS NS : List ℕ) (P : List (List ℕ) × ℕ) (F : List (List (List ℕ))) : Bool :=
  both (both (Nat.beq x.1 10) (Nat.beq x.2.1 n)) (both (both (Nat.ble 1 m) (both (Nat.ble C 96) (Nat.ble n (Nat.mul m C))))
    (both (both (Nat.ble 1 D) (both (Nat.beq W (Nat.add (Nat.mul 5 D) 1)) (both (decide (LS = List.range D)) (decide (NS = List.range W)))))
      (both (Nat.blt (ArrHard.lanes m C n) (Nat.pow 2 (Nat.mul 96 m)))
        (Nat.beq (FarMix.bad (ArrHard.batchOf x.2.2 m C n mirror LS [] [] []) ⟨Nat.mul 96 m, D, W, FarPack.rep (Nat.mul 96 m) W, NS, P.1, P.2⟩ F) 0))))

open ArrHard PairLane FarPack in
theorem mixB_ok {x : AD} {m C n D W : ℕ} {mirror : Bool} {LS NS : List ℕ} {P : List (List ℕ) × ℕ} {F : List (List (List ℕ))}
    (h : mixB x m C n D W mirror LS NS P F = true) : okA x := by
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨hc, hn⟩ := both_true h1
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨m1, h1⟩ := both_true h1
  obtain ⟨m2, m3⟩ := both_true h1
  obtain ⟨h1, h⟩ := both_true h
  obtain ⟨hD, h1⟩ := both_true h1
  obtain ⟨hW, h1⟩ := both_true h1
  obtain ⟨l1, l2⟩ := both_true h1
  obtain ⟨hall, hbad⟩ := both_true h
  obtain rfl := of_decide_eq_true l1
  obtain rfl := of_decide_eq_true l2
  rw [Nat.blt_eq] at hall
  exact okA_of_eq hc hn (okA_of_covered (covered_of (Nat.le_of_ble_eq_true m1) (Nat.le_of_ble_eq_true m2) (Nat.le_of_ble_eq_true m3) fun _ hi _ h =>
    FarMix.sound (batchOf x.2.2 m C n mirror (List.range D) [] [] []) ⟨96 * m, D, W, rep (96 * m) W, List.range W, P.1, P.2⟩ F
      (Nat.le_of_ble_eq_true hD) (beq_eq hW) rfl hall (fun l hl => List.mem_range.mpr hl) (fun l hl => List.mem_range.mpr hl)
      (fun l hl => List.mem_range.mp hl) (Nat.eq_of_beq_eq_true hbad) hi h))

/-- Lane batches for one class array: tables that repeat, or (with `last`) get stuck at their only open entry. -/
def laneB (S T : ℕ) (last : Bool) (Ds : List ℕ) (x : AD) (ns : List ℕ) : Bool :=
  both (bif last then Nat.ble x.1 1 else true) (chunksQ S T last Ds x.2.2 x.2.1 ns 0)
theorem laneB_ok {S T : ℕ} {last : Bool} {Ds : List ℕ} {x : AD} {ns : List ℕ} (h : laneB S T last Ds x ns = true) : okA x := by
  obtain ⟨h1, h⟩ := both_true h
  exact lanes_ok (c := x.1) (fun hl => by subst hl; exact Nat.le_of_ble_eq_true h1) rfl h

/-! ### Tops, groups and the class arrays -/

def topsC (ds : List ℕ) : List Top → List (ℕ × ℕ) → Bool
  | [], [] => true
  | t :: ts, s :: ss => both (startsW [(s.1, 1, s.2)] t.1.1) (both (chkW 64 63 ds t.1.1 t.1.2 0) (topsC ds ts ss))
  | _, _ => false

theorem topsC_ok {ds : List ℕ} {ts : List Top} {ss : List (ℕ × ℕ)} (h : topsC ds ts ss = true) (hf : ∀ x ∈ frL ts, okA x)
    (hh : ∀ x ∈ haL ts, okA x) : ∀ s ∈ ss, okA (s.1, 1, s.2) := by
  induction ts generalizing ss with
  | nil => cases ss with
    | nil => intro s hs; cases hs
    | cons s ss => cases h
  | cons t ts ih => cases ss with
    | nil => cases h
    | cons s ss =>
      obtain ⟨h1, h⟩ := both_true h
      obtain ⟨h2, h3⟩ := both_true h
      have ih := ih h3 (fun x hx => hf x (by rw [frL, List.flatMap_cons]; exact List.mem_append_right _ hx))
        (fun x hx => hh x (by rw [haL, List.flatMap_cons]; exact List.mem_append_right _ hx))
      intro s' hs
      rcases List.mem_cons.mp hs with rfl | hs
      · refine decW_ok (S := 64) (T := 63) (Ds := ds) (g := t.1) (xs := [(s'.1, 1, s'.2)]) ?_ (fun y hy => ?_) _ List.mem_cons_self
        · change both _ _ = true
          rw [both_eq, h1, h2]; rfl
        · rw [← List.take_append_drop t.2 (rest t.1)] at hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hf y (by rw [frL, List.flatMap_cons]; exact List.mem_append_left _ hy)
          · exact hh y (by rw [haL, List.flatMap_cons]; exact List.mem_append_left _ hy)
      · exact ih s' hs

theorem chkW_cat {S T : ℕ} {ds : List ℕ} {E : List AD} (as bs : List BD) (j : ℕ) :
    chkW S T ds E (as ++ bs) j = both (chkW S T ds E as j) (chkW S T ds E bs (j + as.length)) := by
  induction as generalizing j with
  | nil => rfl
  | cons a as ih =>
    change both _ (chkW S T ds E (as ++ bs) (j+1)) = both (both _ (chkW S T ds E as (j+1))) _
    rw [ih, List.length_cons, show j + 1 + as.length = j + (as.length + 1) by omega]
    simp only [both_eq, Bool.and_assoc]

def nthT : List Top → ℕ → Top
  | [], _ => (([], []), 0)
  | x :: _, 0 => x
  | _ :: xs, n+1 => nthT xs n
/-- Batches `j` to `j + l` of top number `i`. -/
def SegC (ds : List ℕ) (ts : List Top) (i j l : ℕ) : Bool := chkW 64 63 ds (nthT ts i).1.1 (((nthT ts i).1.2.drop j).take l) j
def TopD (ds : List ℕ) (ts : List Top) (i : ℕ) : Prop := chkW 64 63 ds (nthT ts i).1.1 (nthT ts i).1.2 0 = true

theorem topD_of {ds : List ℕ} {ts : List Top} {i n : ℕ} (hn : Nat.ble (nthT ts i).1.2.length (20 * n) = true)
    (h : ∀ j < n, SegC ds ts i (20 * j) 20 = true) : TopD ds ts i := by
  have key : ∀ m ≤ n, chkW 64 63 ds (nthT ts i).1.1 ((nthT ts i).1.2.take (20 * m)) 0 = true := by
    intro m
    induction m with
    | zero => intro _; rw [Nat.mul_zero, List.take_zero]; rfl
    | succ m ih =>
      intro hm
      have h1 := ih (by omega)
      have h2 := h m (by omega)
      rw [show 20 * (m+1) = 20 * m + 20 by ring, List.take_add, chkW_cat, h1, both_eq, Bool.true_and, Nat.zero_add]
      by_cases hl : 20 * m ≤ (nthT ts i).1.2.length
      · rw [List.length_take_of_le hl]; exact h2
      · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  have := key n le_rfl
  rwa [List.take_of_length_le (Nat.le_of_ble_eq_true hn)] at this

def headsC : List Top → List (ℕ × ℕ) → Bool
  | [], [] => true
  | t :: ts, s :: ss => both (startsW [(s.1, 1, s.2)] t.1.1) (headsC ts ss)
  | _, _ => false

theorem topsD_ok {ds : List ℕ} {ts : List Top} {ss : List (ℕ × ℕ)} {n : ℕ} (hd : ∀ i < n, TopD ds ts i) (hn : Nat.ble ts.length n = true)
    (h : headsC ts ss = true) (hf : ∀ x ∈ frL ts, okA x) (hh : ∀ x ∈ haL ts, okA x) : ∀ s ∈ ss, okA (s.1, 1, s.2) := by
  refine topsC_ok (ds := ds) (ts := ts) ?_ hf hh
  replace hd : ∀ i < ts.length, TopD ds ts i := fun i hi => hd i (lt_of_lt_of_le hi (Nat.le_of_ble_eq_true hn))
  clear hn hf hh
  induction ts generalizing ss with
  | nil => cases ss with
    | nil => rfl
    | cons s ss => cases h
  | cons t ts ih => cases ss with
    | nil => cases h
    | cons s ss =>
      obtain ⟨h1, h2⟩ := both_true h
      have h3 : chkW 64 63 ds t.1.1 t.1.2 0 = true := hd 0 (by simp)
      have h4 := ih h2 fun i hi => hd (i+1) (by simpa using hi)
      change both _ (both _ _) = true
      simp only [both_eq, h1, h3, h4, Bool.and_self]

/-- One group: its four arrays are decided as soon as the class arrays are. -/
abbrev GrpC (ds : List ℕ) (Cs xs : List AD) (g : Group) (w : Where) : Prop :=
  both (both (startsW xs g.1) (chkW 64 63 ds g.1 g.2 0)) (both (slOK Cs w.1) (splitG (w.1.map (slA Cs)) w.2 (rest g) 0)) = true
theorem grpC_ok {ds : List ℕ} {Cs xs : List AD} {g : Group} {w : Where} (h : GrpC ds Cs xs g w) (hC : ∀ x ∈ Cs, okA x) : ∀ x ∈ xs, okA x := by
  obtain ⟨h1, h2⟩ := both_true h
  exact decW_ok h1 (decC_ok h2 hC)

/-- The same in two halves, so that the kernel holds less at a time: the first `j` batches, then the others and the left-over tables. -/
abbrev GrpA (ds : List ℕ) (xs : List AD) (g : Group) (j : ℕ) : Prop := both (startsW xs g.1) (chkW 64 63 ds g.1 (g.2.take j) 0) = true
abbrev GrpB (ds : List ℕ) (Cs : List AD) (g : Group) (w : Where) (j : ℕ) : Prop :=
  both (chkW 64 63 ds g.1 (g.2.drop j) j) (both (slOK Cs w.1) (splitG (w.1.map (slA Cs)) w.2 (rest g) 0)) = true
theorem grpAB_ok {ds : List ℕ} {Cs xs : List AD} {g : Group} {w : Where} {j : ℕ} (h1 : GrpA ds xs g j) (h2 : GrpB ds Cs g w j)
    (hC : ∀ x ∈ Cs, okA x) : ∀ x ∈ xs, okA x := by
  obtain ⟨a1, a2⟩ := both_true h1
  obtain ⟨b1, b2⟩ := both_true h2
  refine grpC_ok (ds := ds) (Cs := Cs) (g := g) (w := w) ?_ hC
  have e : chkW 64 63 ds g.1 g.2 0 = true := by
    rw [← List.take_append_drop j g.2, chkW_cat, a2, both_eq, Bool.true_and, Nat.zero_add]
    by_cases hl : j ≤ g.2.length
    · rw [List.length_take_of_le hl]; exact b1
    · rw [List.drop_eq_nil_of_le (by omega)]; rfl
  change both (both _ _) _ = true
  rw [a1, e, b2]; rfl

theorem okA_all {xs : List AD} {n : ℕ} (h : ∀ t < n, okA (nthR t xs)) (hn : Nat.ble xs.length n = true) : ∀ x ∈ xs, okA x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have e : ∀ (ys : List AD) (i : ℕ) (hi : i < ys.length), nthR i ys = ys[i] := by
    intro ys
    induction ys with
    | nil => intro i hi; simp at hi
    | cons y ys ih => intro i hi; cases i with
      | zero => rfl
      | succ i => exact ih i (by simpa using hi)
  rw [← e xs i hi]
  exact h i (lt_of_lt_of_le hi (Nat.le_of_ble_eq_true hn))
theorem nthR_take (m : ℕ) (xs : List AD) (t : ℕ) (h : t < m) : nthR t (xs.take m) = nthR t xs := by
  induction xs generalizing m t with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨m, rfl⟩ : ∃ k, m = k+1 := ⟨m-1, by omega⟩
    rw [List.take_succ_cons]
    cases t with
    | zero => rfl
    | succ t => exact ih m t (by omega)
theorem okA_take {xs : List AD} {n : ℕ} (h : ∀ t < n, okA (nthR t xs)) : ∀ x ∈ xs.take n, okA x := by
  refine okA_all (n := n) (fun t ht => ?_) ?_
  · rw [nthR_take _ _ _ ht]; exact h t ht
  · exact Nat.ble_eq_true_of_le (List.length_take_le _ _)

/-- A class array of tables with several late open entries; its own group splits them, using only the arrays before it. -/
abbrev LastC (S T : ℕ) (ds : List ℕ) (Cs : List AD) (n : ℕ) (g : Group) (w : Where) : Prop :=
  both (both (startsW [nthR n Cs] g.1) (chkW S T ds g.1 g.2 0))
    (both (slOK (Cs.take n) w.1) (splitG (w.1.map (slA (Cs.take n))) w.2 (rest g) 0)) = true
theorem lastC_ok {S T : ℕ} {ds : List ℕ} {Cs : List AD} {n : ℕ} {g : Group} {w : Where} (hC : ∀ x ∈ Cs.take n, okA x)
    (h : LastC S T ds Cs n g w) : ∀ x ∈ Cs.take (n+1), okA x := by
  obtain ⟨h2, h3⟩ := both_true h
  refine okA_take (lt_more (fun t ht => ?_) ?_)
  · rw [← nthR_take n Cs t ht]; exact nthR_ok hC t
  · exact decW_ok h2 (decC_ok h3 hC) _ List.mem_cons_self
theorem all_of_take {Cs : List AD} {n : ℕ} (h : ∀ x ∈ Cs.take n, okA x) (hn : Nat.ble Cs.length n = true) : ∀ x ∈ Cs, okA x := by
  rwa [List.take_of_length_le (Nat.le_of_ble_eq_true hn)] at h

/-- The tables that the tops leave over. -/
abbrev HighC (Cs R : List AD) (w : Where) : Prop := both (slOK Cs w.1) (splitG (w.1.map (slA Cs)) w.2 R 0) = true
theorem highC_ok {Cs R : List AD} {w : Where} (h : HighC Cs R w) (hC : ∀ x ∈ Cs, okA x) : ∀ x ∈ R, okA x := decC_ok h hC

/-- Part `k` of a list that is cut into parts of the lengths `cs`. -/
def partA {α : Type} (cs : List ℕ) (k : ℕ) (R : List α) : List α := (R.drop (cs.take k).sum).take (cs.getD k 0)
theorem part_all {α : Type} {p : α → Prop} {cs : List ℕ} {R : List α} (hn : Nat.ble R.length cs.sum = true)
    (h : ∀ k < cs.length, ∀ x ∈ partA cs k R, p x) : ∀ x ∈ R, p x := by
  replace hn := Nat.le_of_ble_eq_true hn
  induction cs generalizing R with
  | nil =>
    intro x hx
    rw [List.sum_nil] at hn
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hn)] at hx
    cases hx
  | cons n ns ih =>
    intro x hx
    rw [← List.take_append_drop n R] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h 0 (by simp) x (by simpa [partA] using hx)
    · refine ih (R := R.drop n) (fun k hk y hy => h (k+1) (by simpa using hk) y ?_) (by rw [List.length_drop]; rw [List.sum_cons] at hn; omega) x hx
      simpa [partA, List.drop_drop] using hy

/-! ### Open tables -/

/-- The 84-bit code `w` and the base-21 code `c` give the same entries. -/
def openChk (w c : ℕ) : Bool := (List.finRange 5).all fun q => (List.finRange 2).all fun a =>
  let d := c / 21 ^ (2 * q.val + a.val) % 21
  Nat.beq d 0 || (w.testBit (42 * a.val + 6 * (2 + (d-1) / 4 % 5) + q.val) && (w.testBit (42 * a.val + 6 * 0 + q.val) == Nat.beq ((d-1) / 2 % 2) 1) &&
    (w.testBit (42 * a.val + 6 * 1 + q.val) == Nat.beq ((d-1) % 2) 0))

theorem get_of_chk {c : ℕ} {tb : Program 5} (h : openChk (enc tb) c = true) (q : Fin 5) (a : Fin 2) (x : ℕ)
    (hx : c / 21 ^ (2 * q.val + a.val) % 21 = x + 1) :
    ∃ m, tb.get (q, a) = some m ∧ m.state.val = x / 4 % 5 ∧ m.write.val = x / 2 % 2 ∧ m.left = decide (x % 2 = 0) := by
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp h q (List.mem_finRange q)) a (List.mem_finRange a)
  simp only [hx, Nat.add_sub_cancel, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
  rcases h1 with h1 | ⟨⟨h1, h2⟩, h3⟩
  · exact absurd (beq_eq h1) (Nat.succ_ne_zero x)
  rw [ArrHard.enc_bit tb q a _ (by omega)] at h1
  rw [ArrHard.enc_bit tb q a 0 (by decide)] at h2
  rw [ArrHard.enc_bit tb q a 1 (by decide)] at h3
  have beq0 : ∀ m k : ℕ, Nat.beq m k = decide (m = k) := fun m k => by
    cases h5 : Nat.beq m k with
    | true => exact (decide_eq_true (beq_eq h5)).symm
    | false => exact (decide_eq_false fun e => by rw [e, Nat.beq_refl] at h5; cases h5).symm
  rw [beq0] at h2 h3
  cases hg : tb.get (q, a) with
  | none => rw [hg] at h1; simp [eb] at h1
  | some m =>
    rw [hg] at h1 h2 h3
    obtain ⟨t, b, l⟩ := m
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [eb] at h1
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at h1
      by_contra hne
      change ¬ t.val = _ at hne
      rw [if_neg (by omega)] at h1
      simp at h1
    · have hbl := b.isLt
      have h2 := decide_eq_decide.mp h2
      simp only [eb] at h2
      rw [if_neg (by decide), if_pos trivial] at h2
      change b.val = _
      omega
    · have h3 := decide_eq_decide.mp h3
      simp only [eb] at h3
      rw [if_neg (by decide), if_neg (by decide), if_pos trivial] at h3
      change l = _
      cases l with
      | false => rw [eq_comm, decide_eq_false_iff_not]; intro h; have := h3.mpr h; simp at this
      | true => rw [eq_comm, decide_eq_true_eq]; exact h3.mp (by simp)

theorem open_tab {c : ℕ} (hc : c ∈ openC) {tb : Program 5} (h : openChk (enc tb) c = true) : TB tb := by
  intro M hm
  refine Or.inr (Or.inr ⟨Equiv.refl _, rfl, c, hc, ?_⟩)
  have hr : reindex M (Equiv.refl _) false = M := by
    funext q a
    simp only [reindex, Equiv.refl_symm, Equiv.refl_apply]
    cases M q a with
    | none => rfl
    | some x => obtain ⟨u, b, d⟩ := x; cases u <;> cases d <;> rfl
  rw [hr]
  intro q a x hx
  obtain ⟨m, hg, ht, hb, hl⟩ := get_of_chk h q a x hx
  have hcm := ongoing_command M (q, a) m (hm _ _ hg)
  obtain ⟨t, b, l⟩ := m
  change M q a = _ at hcm
  have e1 : t = Fin.ofNat 5 (x / 4) := Fin.ext ht
  have e2 : b = Fin.ofNat 2 (x / 2) := Fin.ext hb
  change l = _ at hl
  rw [hcm, Move.command, ← e1, ← e2, hl]
  by_cases h4 : x % 2 = 0
  · simp [h4]
  · have h5 : x % 2 = 1 := by omega
    simp [h5]

/-- Every table of the array of open tables is on the list of exceptions. -/
def openB (x : AD) : Bool := (List.range x.2.1).all fun i => openC.any fun c => openChk (lane 96 x.2.2 i % 2^84) c
theorem openB_ok {x : AD} (h : openB x = true) : okA x := by
  intro i hi tb code _
  obtain ⟨c, hc, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))
  refine open_tab hc ?_
  rw [code]; exact h

/-! ### Tables with a block closure of their own: base-21 code and search parameters -/

/-- Every table with code `c` has a finite certificate. -/
def RegC (c : ℕ) : Prop := ∀ tb : Program 5, BlkClo.Fits c tb → TabReg tb
def CertD (cs : List (ℕ × ℕ)) : Prop := ∀ c ∈ cs, RegC c.1
/-- The closures `ts` belong to the tables `cs`; the codes in `big` are checked elsewhere. -/
noncomputable def chkL (big : List ℕ) : List (ℕ × ℕ) → List BlkClo.Hint.Tup → Bool
  | [], _ => true
  | c :: cs, ts => bif big.any (Nat.beq c.1) then chkL big cs ts else match ts with
    | [] => false
    | t :: ts => both (BlkClo.chk c.1 (BlkClo.Dat.of t)) (chkL big cs ts)
theorem chkL_ok {big : List ℕ} (hb : ∀ c ∈ big, RegC c) {cs : List (ℕ × ℕ)} {ts : List BlkClo.Hint.Tup} (h : chkL big cs ts = true) :
    CertD cs := by
  induction cs generalizing ts with
  | nil => intro c hc; cases hc
  | cons c cs ih =>
    have key : RegC c.1 ∧ CertD cs := by
      cases e : big.any (Nat.beq c.1) with
      | true =>
        unfold chkL at h
        rw [e, cond_true] at h
        obtain ⟨b, hb1, hb2⟩ := List.any_eq_true.mp e
        exact ⟨(Nat.eq_of_beq_eq_true hb2) ▸ hb b hb1, ih h⟩
      | false =>
        cases ts with
        | nil => unfold chkL at h; rw [e, cond_false] at h; cases h
        | cons t ts =>
          unfold chkL at h
          rw [e, cond_false] at h
          obtain ⟨h1, h2⟩ := both_true h
          exact ⟨fun tb hf => BlkClo.chk_sound h1 hf, ih h2⟩
    intro c' hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact key.1
    · exact key.2 c' hc

def matchC (a : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], _ => true
  | c :: cs, i => both (openChk (wcode a i) c.1) (matchC a cs (Nat.succ i))
theorem matchC_ok {a : ℕ} {cs : List (ℕ × ℕ)} {i : ℕ} (h : matchC a cs i = true) :
    ∀ (k : ℕ) (hk : k < cs.length), openChk (wcode a (i + k)) (cs[k]).1 = true := by
  induction cs generalizing i with
  | nil => intro k hk; simp at hk
  | cons c cs ih =>
    obtain ⟨h1, h2⟩ := both_true h
    intro k hk
    cases k with
    | zero => exact h1
    | succ k =>
      have := ih h2 k (by simpa using hk)
      rwa [show Nat.succ i + k = i + (k + 1) by omega] at this
/-- The class array holds the tables of the list, in this order. -/
def certB (x : AD) (cs : List (ℕ × ℕ)) : Bool := both (Nat.ble x.2.1 cs.length) (matchC x.2.2 cs 0)
theorem certB_ok {x : AD} {cs : List (ℕ × ℕ)} (h : certB x cs = true) (hd : CertD cs) : okA x := by
  obtain ⟨h1, h2⟩ := both_true h
  intro i hi tb code _
  have hl : i < cs.length := lt_of_lt_of_le hi (Nat.le_of_ble_eq_true h1)
  have h3 := matchC_ok h2 i hl
  rw [Nat.zero_add] at h3
  have e : wcode x.2.2 i = enc tb := by
    rw [code]; exact (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide : 84 ≤ 96))).symm
  rw [e] at h3
  refine treeR_of_tab (hd _ (List.getElem_mem hl) tb ?_)
  intro q a z hz
  obtain ⟨m, k1, k2, k3, k4⟩ := get_of_chk h3 q a z hz
  have : z + 1 < 21 := by rw [← show BlkClo.dg _ _ _ = z + 1 from hz]; exact Nat.mod_lt _ (by decide)
  exact ⟨m, k1, by omega, k3, k4⟩

end BB5.Engine

/-! All data of a slice in one tuple, computed once while the file is read, and the checks by number. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- What the kernel needs for one class array: class, six numbers, four lists, hints. -/
abbrev Desc := ℕ × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ) × List (List (List ℕ)) × List (List ℕ) × ℕ

/-- Tops, arrays with three open entries, group sizes, groups, class arrays, their descriptions, groups of the arrays that are split
once more (with their class), places of the left-over tables, block closures in parts, and the tables that have one (code and parameter). -/
abbrev DataP := List (GroupP × ℕ) × List AD × List ℕ × List GroupP × List (ℕ × ℕ × List ℕ) × List Desc × List (ℕ × GroupP) × List Where ×
  List (ℕ × List BlkClo.Hint.Tup) × List (ℕ × ℕ)

def zT (Z : DataP) : List Top := unT Z.1
def zF (Z : DataP) : List AD := Z.2.1
def zC (Z : DataP) : List ℕ := Z.2.2.1
def zG (Z : DataP) : List GroupP := Z.2.2.2.1
def zP (Z : DataP) : List AD := joinPs Z.2.2.2.2.1
def zD (Z : DataP) : List Desc := Z.2.2.2.2.2.1
def zL (Z : DataP) : List (ℕ × GroupP) := Z.2.2.2.2.2.2.1
def zW (Z : DataP) : List Where := Z.2.2.2.2.2.2.2.1
def zB (Z : DataP) : List (ℕ × List BlkClo.Hint.Tup) := Z.2.2.2.2.2.2.2.2.1
def zK (Z : DataP) : List (ℕ × ℕ) := Z.2.2.2.2.2.2.2.2.2

/-! ### Building the data. Nothing here needs a proof. -/

/-- States and digits of an automaton: four bits per digit, and a last digit 1, or 2 for the mirror image. -/
def libD (z : ℕ) : ℕ × ℕ × Array ℕ :=
  let D := Nat.log2 z / 8
  (z >>> (8*D) - 1, D, (Array.range (2*D)).map fun i => (z >>> (4*i)) % 16)
def batchD (l : ℕ × ℕ × Array ℕ) : ℕ := (if l.2.1 ≤ 5 then 0 else if l.2.1 = 6 then 2 else if l.2.1 ≤ 8 then 4 else 6) + l.1

/-- Entry masks of the tables `cs` for the kernel's order of lanes. -/
def srcA (cs : Array ℕ) (m C : ℕ) (mirror : Bool) (D : ℕ) (d : Array ℕ) : RegLane.Hint.Src :=
  let n := cs.size
  if n < 2000 then
    let ds := (Array.range (96*m)).map fun i => if i % 96 < C ∧ m*(i % 96) + i/96 < n then cs[m*(i % 96) + i/96]! % 2^84 else 0
    let all := ArrHard.lanesC m C n
    let s := planes ds
    { s with D := D, d := d, all := all, v := s.v.map fun r => r.map fun v => if mirror then all ^^^ v else v }
  else srcR ((Array.range C).map fun c => pack96 (cs.extract (m*c) (m*c+m))) m n mirror D d

/-- Sizes of the lane batches. -/
def szs (n N : ℕ) : List ℕ := (List.range ((n+N-1)/N)).map fun i => min N (n - N*i)

def descOf (lib : Array (ℕ × Array ℕ)) (prs : Array (ℕ × ℕ)) (lf : Array (ℕ × ℕ × Array ℕ)) (dsB dsC dsD dsE dsF : List ℕ) (p : PieceR) : Desc :=
  let (k, _, cs, pk) := p
  let n := cs.size
  let C := min 96 n
  let m := (n + C - 1) / C
  let no : List ℕ × List ℕ × List ℕ × List ℕ := ([], [], [], [])
  if k < 50 then
    let (a, b) := prs[k]!
    let (A, f) := lib[a]!
    let (B, g) := lib[b]!
    let S := closeW (srcA cs m C false A f) B g
    (k, (m, C, n, A, B, 0), (List.range A, List.range B, f.toList, g.toList),
      (List.range 10).map fun i => (List.range A).map fun l => (List.range B).map fun r => S[(i*A+l)*B+r]!, [], 0)
  else if k < 60 then
    let (S, ds, N) := if k < 52 then (128, dsB, 512) else if k < 54 then (256, dsC, 256) else if k < 56 then (1024, dsD, 64) else
      if k < 58 then (4096, dsE, 4) else (8192, dsF, 2)
    (k, (S, S-1, k % 2, 0, 0, 0), (ds, szs n N, [], []), [], [], 0)
  else if k < 96 then
    let D := (lf.filter fun l => batchD l = k - 60).foldl (fun x l => max x l.2.1) 0
    let r := (k - 60) % 2
    let F := FarMix.masks D (96*m) (fun i => 96 * (i % m) + i / m) (lf.map fun l => l.2.2) n pk
    let H := hintM (srcA cs m C (r = 1) D #[]) F (96*m)
    (k, (m, C, n, D, 5*D+1, r), (List.range D, List.range (5*D+1), [], []), F, H.1, H.2)
  else (k, (0, 0, 0, 0, 0, 0), no, [], [], 0)

/-- Block closures in parts of at most `lim` macro nodes. -/
def cloParts (lim : ℕ) (big : List ℕ) (cf : List (ℕ × ℕ)) : List (ℕ × List BlkClo.Hint.Tup) := Id.run do
  let mut out := #[]
  let mut cur := #[]
  let mut n := 0
  let mut w := 0
  for (c, p) in cf do
    if big.contains c then n := n + 1 else
      let t := BlkClo.Hint.build c p
      let v := t.2.2.2.2.2.2.2.1
      if w + v > lim ∧ cur.size > 0 then
        out := out.push (n, cur.toList)
        cur := #[]
        n := 0
        w := 0
      cur := cur.push t
      n := n + 1
      w := w + v
  return (out.push (n, cur.toList)).toList

/-- Base-21 code of a table from its 84-bit code. -/
def code21 (w : ℕ) : ℕ := (List.range 10).foldl (fun c i =>
  let q := i / 2
  let e := w >>> (42 * (i % 2) + q)
  match (List.range 5).find? fun t => e.testBit (6 * (2 + t)) with
  | none => c
  | some t => c + (1 + 4 * t + 2 * (e % 2) + (if e.testBit 6 then 0 else 1)) * 21 ^ i) 0

/-- Everything. `pars`: parameters of the tables with a block closure, in the order of their codes. `pick`: automaton numbers, and marks 1016 to 1023 stored right after them. `long`: tables with two open entries that are
reached only after 255 steps (84-bit codes). -/
def mkAll (dsA dsB dsC dsD dsE dsF : List ℕ) (starts : List (ℕ × ℕ)) (lib : Array (ℕ × Array ℕ)) (prs : Array (ℕ × ℕ))
    (libF : Array ℕ) (pick : Array ℕ) (pars : Array ℕ) (big long : List ℕ) : DataP := Id.run do
  let tops := starts.map (topG dsA)
  let fr := frL tops
  let cuts := tops.flatMap fun t => List.replicate (t.2/4) 4 ++ if t.2 % 4 = 0 then [] else [t.2 % 4]
  let mut gs := #[]
  let mut pools := #[]
  let mut at' := 0
  let fa := fr.toArray
  for n in cuts do
    let b := build 64 63 64 dsA 3 1 (codesL (fa.extract at' (at'+n)).toList)
    at' := at' + n
    gs := gs.push (packG (conv b))
    pools := pools.push (poolOf b.2.1)
  pools := pools.push (poolOf (haL tops))
  let all := pools.foldl (· ++ ·) #[]
  let mut cl := classify lib prs dsB dsC all
  if !long.isEmpty then
    for i in [0:cl.size] do
      if cl[i]! = 99 ∧ long.contains all[i]!.2 then cl := cl.set! i 102
  let late := fun k => ((Array.range all.size).filter fun i => cl[i]! = k).map fun i =>
    let c := (all[i]!).2
    c + 2^(84 + (scan c 1100).getD 0)
  let ex := ((chunks 16 (late 98)).map fun ch => (98, build 256 255 16 dsC 2 1 ch)) ++
    ((chunks 16 (late 100)).map fun ch => (100, build 256 255 16 dsC 3 1 ch)) ++
    (chunks 16 (late 102)).map fun ch => (102, build 1024 1023 16 dsD 2 1 ch)
  let exP := ex.map fun e => poolOf e.2.2.1
  let mut cls := #[]
  at' := 0
  for p in pools do
    cls := cls.push (cl.extract at' (at' + p.size))
    at' := at' + p.size
  let lf := libF.map libD
  let pk := pick.map fun a => if a < lf.size then a else a - lf.size + 1016
  let (ps, wh) := mkPlan (pools ++ exP) (cls ++ exP.map (classify lib prs dsB dsC)) pk (lf.map batchD)
  let cf := (((ps.filter fun p => p.1 = 96).map fun p => p.2.2.1.map code21).foldl (· ++ ·) #[]).zip pars
  return ((packT tops), fr, cuts, gs.toList, (ps.map fun p => (p.2.1, p.2.2.1.size, ((chunks 1200 p.2.2.1).map pack96).toList)).toList,
    ((ps.filter fun p => p.1 < 98).map (descOf lib prs lf dsB dsC dsD dsE dsF)).toList,
    (ex.map fun e => (e.1, packG (conv e.2))).toList, wh.toList, cloParts 6000 big cf.toList, cf.toList)

/-! ### The checks -/

def nthD {α : Type} (d : α) (n : ℕ) (l : List α) : α :=
  List.rec (motive := fun _ => ℕ → α) (fun _ => d) (fun x _ ih n => Nat.rec (motive := fun _ => α) x (fun m _ => ih m) n) l n

def unB (b : List (ℕ × ℕ × List (ℕ × ℕ × ℕ × ℕ))) : List BD :=
  b.map fun b => (b.1, b.2.1, b.2.2.map fun p => (unPL p.1 p.2.1, p.2.2.1, p.2.2.2))
/-- Group `k`, first half: it starts with its arrays, and its first 18 batches are right. -/
def grpK1 (ds : List ℕ) (Z : DataP) (k : ℕ) : Bool := match nthD ([], []) k (zG Z) with
  | (a, b) => both (startsW (partA (zC Z) k (zF Z)) a) (chkW 64 63 ds a ((unB b).take 18) 0)
/-- Second half: the other batches, and every left-over table is in a class array. -/
def grpK2 (ds : List ℕ) (Z : DataP) (k : ℕ) : Bool := match nthD ([], []) k (zG Z), nthD ([], 0) k (zW Z) with
  | (a, b), (s, w) => both (chkW 64 63 ds a ((unB b).drop 18) 18) (both (slOK (zP Z) s) (splitG (s.map (slA (zP Z))) w (a.drop (unB b).length) 0))

theorem grpK_ok {ds : List ℕ} {Z : DataP} {k : ℕ} (h1 : grpK1 ds Z k = true) (h2 : grpK2 ds Z k = true) (hC : ∀ x ∈ zP Z, okA x) :
    ∀ x ∈ partA (zC Z) k (zF Z), okA x := by
  unfold grpK1 at h1
  unfold grpK2 at h2
  generalize nthD ([], []) k (zG Z) = g at h1 h2
  generalize nthD ([], 0) k (zW Z) = w at h2
  obtain ⟨a, b⟩ := g
  obtain ⟨s, w⟩ := w
  exact grpAB_ok (g := unG (a, b)) (w := (s, w)) (j := 18) h1 h2 hC

/-- One class array against its description. -/
noncomputable def pieceK (cf : List (ℕ × ℕ)) (x : AD) : Desc → Bool
  | (k, (a, b, c, d, e, f), (l1, l2, l3, l4), H, Q, q) =>
    bif Nat.ble k 49 then pairB x a b c d e l1 l2 l3 l4 H else
    bif Nat.ble k 59 then Bool.rec (motive := fun _ => Bool) (laneB a b false l1 x l2) (laneB a b true l1 x l2) (Nat.beq c 1) else
    bif Nat.ble k 95 then Bool.rec (motive := fun _ => Bool) (mixB x a b c d e false l1 l2 (Q, q) H) (mixB x a b c d e true l1 l2 (Q, q) H) (Nat.beq f 1) else
    bif Nat.beq k 96 then certB x cf else openB x

theorem pieceK_ok {cf : List (ℕ × ℕ)} (hc : CertD cf) {x : AD} {d : Desc} (h : pieceK cf x d = true) : okA x := by
  obtain ⟨k, ⟨a, b, c, d, e, f⟩, ⟨l1, l2, l3, l4⟩, H, Q, q⟩ := d
  unfold pieceK at h
  dsimp only at h
  cases h1 : Nat.ble k 49 with
  | true => rw [h1, cond_true] at h; exact pairB_ok h
  | false =>
    rw [h1, cond_false] at h
    cases h2 : Nat.ble k 59 with
    | true =>
      rw [h2, cond_true] at h
      cases h3 : Nat.beq c 1 with
      | true => rw [h3] at h; exact laneB_ok h
      | false => rw [h3] at h; exact laneB_ok h
    | false =>
      rw [h2, cond_false] at h
      cases h3 : Nat.ble k 95 with
      | true =>
        rw [h3, cond_true] at h
        cases h4 : Nat.beq f 1 with
        | true => rw [h4] at h; exact mixB_ok h
        | false => rw [h4] at h; exact mixB_ok h
      | false =>
        rw [h3, cond_false] at h
        cases h4 : Nat.beq k 96 with
        | true => rw [h4, cond_true] at h; exact certB_ok h hc
        | false => rw [h4, cond_false] at h; exact openB_ok h

/-- Class array number `t`, if it has a description. -/
noncomputable def piK (cf : List (ℕ × ℕ)) (Z : DataP) (t : ℕ) : Bool :=
  bif Nat.ble (zD Z).length t then true else pieceK cf (nthR t (zP Z)) (nthD (97, (0, 0, 0, 0, 0, 0), ([], [], [], []), [], [], 0) t (zD Z))

/-- Array number `n1 + i` is split once more, by its own group, using only the arrays before it. -/
def tailB (S T : ℕ) (ds : List ℕ) (Cs : List AD) (n : ℕ) (g : GroupP) (w : Where) : Bool := match g, w with
  | (a, b), (s, w) => both (both (startsW [nthR n Cs] a) (chkW S T ds a (unB b) 0))
    (both (slOK (Cs.take n) s) (splitG (s.map (slA (Cs.take n))) w (a.drop (unB b).length) 0))
theorem tailB_ok {S T : ℕ} {ds : List ℕ} {Cs : List AD} {n : ℕ} {g : GroupP} {w : Where} (hC : ∀ x ∈ Cs.take n, okA x)
    (h : tailB S T ds Cs n g w = true) : ∀ x ∈ Cs.take (n+1), okA x := by
  obtain ⟨a, b⟩ := g
  obtain ⟨s, w⟩ := w
  exact lastC_ok (g := unG (a, b)) (w := (s, w)) hC h
def taK (dsC dsD : List ℕ) (Z : DataP) (i : ℕ) : Bool :=
  bif Nat.ble (zL Z).length i then true else match nthD (0, ([], [])) i (zL Z) with
    | (k, g) => bif Nat.ble k 100 then tailB 256 255 dsC (zP Z) ((zD Z).length + i) g (nthD ([], 0) ((zC Z).length + 1 + i) (zW Z))
      else tailB 1024 1023 dsD (zP Z) ((zD Z).length + i) g (nthD ([], 0) ((zC Z).length + 1 + i) (zW Z))

theorem pieces_ok {cf : List (ℕ × ℕ)} (hc : CertD cf) {dsC dsD : List ℕ} {Z : DataP} {N2 N3 : ℕ} (h2 : ∀ t < N2, piK cf Z t = true)
    (h3 : ∀ i < N3, taK dsC dsD Z i = true) (l2 : Nat.ble (zD Z).length N2 = true) (l3 : Nat.ble (zL Z).length N3 = true)
    (l : Nat.ble (zP Z).length ((zD Z).length + (zL Z).length) = true) : ∀ x ∈ zP Z, okA x := by
  replace l2 := Nat.le_of_ble_eq_true l2
  replace l3 := Nat.le_of_ble_eq_true l3
  have h0 : ∀ x ∈ (zP Z).take (zD Z).length, okA x := okA_take fun t ht => by
    have := h2 t (by omega)
    unfold piK at this
    rw [show Nat.ble (zD Z).length t = false from Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; omega, cond_false] at this
    exact pieceK_ok hc this
  have key : ∀ i ≤ (zL Z).length, ∀ x ∈ (zP Z).take ((zD Z).length + i), okA x := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have h := h3 i (by omega)
      unfold taK at h
      rw [show Nat.ble (zL Z).length i = false from Bool.eq_false_iff.mpr fun h => by have := Nat.le_of_ble_eq_true h; omega, cond_false] at h
      generalize nthD (0, ([], [])) i (zL Z) = g at h
      obtain ⟨k, g⟩ := g
      dsimp only at h
      cases h1 : Nat.ble k 100 with
      | true => rw [h1, cond_true] at h; exact tailB_ok (ih (by omega)) h
      | false => rw [h1, cond_false] at h; exact tailB_ok (ih (by omega)) h
  exact all_of_take (key _ le_rfl) l

/-- Part `j` of the block closures. -/
noncomputable def clK (big : List ℕ) (cf : List (ℕ × ℕ)) (Z : DataP) (j : ℕ) : Bool :=
  chkL big (partA ((zB Z).map Prod.fst) j cf) (nthD (0, []) j (zB Z)).2
theorem clK_ok {big : List ℕ} (hb : ∀ c ∈ big, RegC c) {cf : List (ℕ × ℕ)} {Z : DataP} {N : ℕ} (h : ∀ j < N, clK big cf Z j = true)
    (l1 : Nat.ble (zB Z).length N = true) (l2 : Nat.ble cf.length ((zB Z).map Prod.fst).sum = true) : CertD cf := by
  refine part_all l2 fun k hk => ?_
  rw [List.length_map] at hk
  exact chkL_ok hb (h k (lt_of_lt_of_le hk (Nat.le_of_ble_eq_true l1)))

/-- Everything together: the start tables are decided. -/
theorem starts_of {ds dsC dsD : List ℕ} {Z : DataP} (hc : CertD (zK Z)) {ss : List (ℕ × ℕ)} {N1 N2 N3 N4 N5 : ℕ}
    (h1 : ∀ k < N1, grpK1 ds Z k = true ∧ grpK2 ds Z k = true) (h2 : ∀ t < N2, piK (zK Z) Z t = true) (h3 : ∀ i < N3, taK dsC dsD Z i = true)
    (h4 : ∀ i < N4, ∀ j < N5, SegC ds (zT Z) i (20 * j) 20 = true)
    (hh : HighC (zP Z) (haL (zT Z)) (nthD ([], 0) (zC Z).length (zW Z))) (hf : frL (zT Z) = zF Z) (ht : headsC (zT Z) ss = true)
    (l1 : Nat.ble (zC Z).length N1 = true) (l2 : Nat.ble (zD Z).length N2 = true) (l3 : Nat.ble (zL Z).length N3 = true)
    (l4 : Nat.ble (zT Z).length N4 = true) (l5 : (zT Z).all (fun t => Nat.ble t.1.2.length (20 * N5)) = true)
    (l : Nat.ble (zP Z).length ((zD Z).length + (zL Z).length) = true) (lc : Nat.ble (zF Z).length (zC Z).sum = true) :
    ∀ s ∈ ss, okA (s.1, 1, s.2) := by
  have hC := pieces_ok hc h2 h3 l2 l3 l
  have nth_len : ∀ (ts : List Top) (i : ℕ), ts.all (fun t => Nat.ble t.1.2.length (20 * N5)) = true →
      Nat.ble (nthT ts i).1.2.length (20 * N5) = true := by
    intro ts
    induction ts with
    | nil => intro i _; exact Nat.ble_eq_true_of_le (Nat.zero_le _)
    | cons t ts ih =>
      intro i h
      rw [List.all_cons, Bool.and_eq_true] at h
      cases i with
      | zero => exact h.1
      | succ i => exact ih i h.2
  have hF : ∀ x ∈ zF Z, okA x := part_all lc fun k hk => by
    have h := h1 k (lt_of_lt_of_le hk (Nat.le_of_ble_eq_true l1))
    exact grpK_ok h.1 h.2 hC
  exact topsD_ok (fun i hi => topD_of (nth_len _ i l5) (h4 i hi)) l4 ht (hf ▸ hF) (highC_ok hh hC)

/-! ### Fixed data: periods, and the pairs of small automata -/

/-- Periods that are tried in the lane passes with 63, 127 and 255 steps. -/
def dsA : List ℕ := [12, 10, 9, 16, 14, 11, 13, 15, 7, 17, 18, 19, 20, 21, 22]
def dsB : List ℕ := [24, 30, 18, 14, 11, 13, 16, 17, 20, 19, 15, 21, 22, 23, 25, 26, 28, 27, 29, 31, 33, 34, 32, 36]
def dsC : List ℕ := [22, 19, 26, 17, 24, 30, 21, 28, 27, 23, 31, 40, 35, 32, 29, 37, 33, 34, 36, 25, 38, 39, 42, 41, 43, 46, 48, 44, 47, 45, 20, 49, 50, 56, 54]
/-- Small automata for the pairs, and the pairs. -/
def libP : Array (ℕ × Array ℕ) := #[(6, #[0, 1, 2, 3, 0, 1, 4, 5, 0, 1, 2, 3]), (6, #[0, 1, 2, 3, 4, 1, 5, 3, 4, 4, 4, 4]), (6, #[0, 1, 2, 3, 2, 2, 0, 4, 2, 5, 0, 4]), (5, #[0, 1, 2, 3, 2, 4, 4, 3, 4, 4]), (7, #[0, 1, 2, 3, 4, 4, 5, 6, 4, 4, 4, 4, 0, 1]), (5, #[0, 1, 2, 3, 2, 1, 4, 4, 4, 4]), (6, #[0, 1, 2, 3, 4, 5, 4, 4, 4, 4, 2, 3]), (2, #[0, 1, 0, 1]), (4, #[0, 1, 2, 3, 0, 1, 2, 3]), (8, #[0, 1, 2, 3, 4, 5, 6, 7, 0, 1, 2, 3, 4, 5, 6, 7]), (3, #[0, 1, 0, 2, 0, 1]), (4, #[0, 1, 0, 2, 0, 3, 0, 3]), (6, #[0, 1, 2, 3, 4, 5, 2, 3, 2, 1, 5, 5]), (7, #[0, 1, 2, 3, 2, 2, 4, 5, 2, 6, 2, 3, 2, 2]), (7, #[0, 1, 2, 3, 4, 1, 5, 5, 5, 5, 6, 6, 6, 6]), (6, #[0, 1, 2, 3, 4, 5, 2, 3, 4, 4, 4, 4]), (6, #[0, 1, 2, 1, 3, 4, 4, 5, 4, 4, 4, 4]), (7, #[0, 1, 2, 3, 2, 2, 4, 5, 6, 2, 4, 1, 2, 2]), (6, #[0, 1, 2, 3, 4, 5, 3, 3, 0, 1, 3, 3]), (5, #[0, 1, 2, 3, 4, 1, 2, 1, 2, 1]), (6, #[0, 1, 2, 3, 4, 3, 2, 5, 4, 4, 4, 4]), (6, #[0, 1, 2, 3, 4, 5, 3, 3, 3, 1, 3, 3]), (7, #[0, 1, 2, 3, 4, 5, 4, 5, 4, 4, 6, 3, 4, 5]), (6, #[0, 1, 2, 3, 4, 4, 4, 5, 4, 4, 4, 1]), (7, #[0, 1, 2, 3, 4, 5, 6, 6, 2, 3, 2, 3, 6, 6]), (6, #[0, 1, 2, 3, 4, 4, 5, 1, 4, 4, 4, 4]), (5, #[0, 1, 2, 3, 4, 1, 2, 1, 4, 4]), (7, #[0, 1, 2, 3, 4, 5, 0, 6, 4, 4, 4, 4, 2, 3]), (7, #[0, 1, 2, 3, 4, 1, 5, 4, 6, 6, 6, 1, 6, 6]), (6, #[0, 1, 2, 2, 3, 4, 5, 5, 2, 2, 5, 5]), (6, #[0, 1, 2, 3, 4, 5, 4, 1, 4, 4, 4, 2]), (6, #[0, 1, 2, 3, 4, 5, 4, 4, 4, 4, 0, 1]), (6, #[0, 1, 2, 3, 0, 1, 4, 5, 4, 4, 4, 4]), (7, #[0, 1, 2, 3, 4, 1, 5, 6, 2, 5, 5, 5, 5, 5])]
def prsP : Array (ℕ × ℕ) := #[(7, 7), (7, 15), (15, 7), (8, 8), (7, 14), (14, 7), (7, 5), (6, 7), (32, 7), (7, 28), (20, 7), (7, 18), (8, 26), (27, 10), (16, 8), (1, 8), (11, 25), (3, 15), (15, 3), (9, 11), (25, 25), (25, 6), (6, 6), (6, 25), (30, 2), (15, 12), (32, 2), (31, 21), (24, 25), (19, 13), (26, 14), (23, 17), (29, 33), (33, 29), (14, 20), (0, 24), (13, 25), (22, 13), (14, 14), (4, 4), (27, 22)]

end BB5.Engine

/-! From the checked tables to the wording of the reduction step. -/

namespace BB5.Late
open Turing Turing.BusyBeaver

/-- The survival hypothesis of the step, word for word. -/
def Alive (P : Machine (Fin 2) (Fin 5)) : Prop :=
  (∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
    (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧
      ∃ q d, P q 0 = some (some 0, Stmt.write 0 d)

end BB5.Late

namespace BB5.Final
open Turing Turing.BusyBeaver BeaverBound

/-- Entry `x` of a table, as in the codes. -/
def mvC (x : ℕ) : Move 5 := ⟨Fin.ofNat 5 (x / 4), Fin.ofNat 2 (x / 2), Nat.beq (x % 2) 0⟩
def digC (c : ℕ) (k : Key 5) : ℕ := c / 21 ^ (2 * k.1.val + k.2.val) % 21
/-- The table with base-21 code `c`. -/
def tabC (c : ℕ) : Program 5 :=
  ([(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)] : List (Key 5)).filterMap fun k =>
    if digC c k = 0 then none else some (k, mvC (digC c k - 1))

theorem matches_tabC {c : ℕ} {M : MachineOf 5} (h : FitsC c M) : Matches M (tabC c) := by
  have key : ∀ (ks : List (Key 5)) (k : Key 5) (m : Move 5),
      Program.get (ks.filterMap fun k => if digC c k = 0 then none else some (k, mvC (digC c k - 1))) k = some m →
      digC c k ≠ 0 ∧ m = mvC (digC c k - 1) := by
    intro ks
    induction ks with
    | nil => intro k m h; cases h
    | cons x xs ih =>
      intro k m h
      by_cases h0 : digC c x = 0
      · rw [List.filterMap_cons, if_pos h0] at h
        exact ih k m h
      · rw [List.filterMap_cons, if_neg h0] at h
        by_cases hk : k = x
        · subst hk
          rw [Program.get, if_pos rfl] at h
          exact ⟨h0, (Option.some.inj h).symm⟩
        · rw [Program.get, if_neg hk] at h
          exact ih k m h
  intro k m hm
  obtain ⟨h0, rfl⟩ := key _ _ _ hm
  have h1 := h k.1 k.2 (digC c k - 1) (by change digC c k = _; omega)
  unfold ongoing
  rw [h1]
  unfold mvC
  rcases Nat.mod_two_eq_zero_or_one (digC c k - 1) with e | e
  · rw [e]; rfl
  · rw [e]; rfl

theorem multi_add (P : Machine (Fin 2) (Fin 5)) (c : Cfg (Fin 2) (Fin 5)) (i j : ℕ) :
    P.multiStep c (i + j) = (P.multiStep c i).bind fun c' => P.multiStep c' j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Machine.multiStep_succ, ih]
    cases P.multiStep c i with
    | none => rfl
    | some c' => simp [Machine.multiStep_succ]

theorem alive_mono {P : Machine (Fin 2) (Fin 5)} {c : Cfg (Fin 2) (Fin 5)} {i j : ℕ} (hij : i ≤ j)
    (h : ∃ q T, P.multiStep c j = some ⟨some q, T⟩) : ∃ q T, P.multiStep c i = some ⟨some q, T⟩ := by
  obtain ⟨q, T, h⟩ := h
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [multi_add] at h
  cases hi : P.multiStep c i with
  | none => rw [hi] at h; cases h
  | some c' =>
    obtain ⟨u, U⟩ := c'
    cases u with
    | some u => exact ⟨u, U, rfl⟩
    | none =>
      rw [hi] at h
      cases k with
      | zero => simp at h
      | succ k =>
        have h1 : P.multiStep (⟨none, U⟩ : Cfg (Fin 2) (Fin 5)) 1 = none := rfl
        have h2 := Machine.multiStep_eq_none_mono h1 (show 1 ≤ k + 1 by omega)
        change P.multiStep _ (k + 1) = _ at h
        rw [h2] at h
        cases h

/-- The machine that stops at every missing entry of the table. -/
def macC (c : ℕ) : Machine (Fin 2) (Fin 5) := fun q a =>
  if c / 21 ^ (2 * q.val + a.val) % 21 = 0 then none else
    some (some (Fin.ofNat 5 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 4)),
      Stmt.write (Fin.ofNat 2 ((c / 21 ^ (2 * q.val + a.val) % 21 - 1) / 2))
        (if (c / 21 ^ (2 * q.val + a.val) % 21 - 1) % 2 = 1 then Dir.right else Dir.left))

theorem follow {c : ℕ} {P : MachineOf 5} (hf : FitsC c P) (j : ℕ) (s : Cfg (Fin 2) (Fin 5))
    (h : (macC c).multiStep (Machine.init []) j = some s) : P.multiStep (Machine.init []) j = some s := by
  have hsub : ∀ q a out, macC c q a = some out → P q a = some out := by
    intro q a out h
    unfold macC at h
    by_cases h1 : c / 21 ^ (2 * q.val + a.val) % 21 = 0
    · rw [if_pos h1] at h; cases h
    · rw [if_neg h1] at h
      rw [← h]
      exact hf q a (c / 21 ^ (2 * q.val + a.val) % 21 - 1) (by omega)
  induction j generalizing s with
  | zero => exact h
  | succ j ih =>
    rw [Machine.multiStep_succ] at h
    obtain ⟨⟨q, T⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    rw [Machine.multiStep_succ, ih _ h1, Option.bind_some]
    cases q with
    | none => cases h2
    | some q =>
      change (macC c q T.head).map _ = _ at h2
      change (P q T.head).map _ = _
      cases hm : macC c q T.head with
      | none => rw [hm] at h2; cases h2
      | some out => rw [hm] at h2; rw [hsub _ _ _ hm]; exact h2

/-- State of the table's run after `j` steps; 5 if it has stopped. -/
def staC (c j : ℕ) : ℕ := match (macC c).multiStep (Machine.init []) j with
  | some ⟨some q, _⟩ => q.val
  | _ => 5

theorem staC_run {c j : ℕ} {P : MachineOf 5} (hf : FitsC c P) (h : staC c j < 5) :
    ∃ q T, P.multiStep (Machine.init []) j = some ⟨some q, T⟩ ∧ q.val = staC c j := by
  unfold staC at h ⊢
  split at h
  · rename_i q T e
    exact ⟨q, T, follow hf j _ e, rfl⟩
  · omega

/-- At step `t` the run of the table is in state `k` for the first time, and before it only in smaller states. -/
def firstC (c k t : ℕ) : Bool := Nat.beq (staC c t) k && (List.range t).all fun i => Nat.blt (staC c i) k
/-- The states 1, 2 and 3 are met in this order within 100 steps. -/
def orderC (c : ℕ) : Bool := [1, 2, 3].all fun k => (List.range 100).any (firstC c k)

theorem name_eq {P : MachineOf 5} {e : Fin 5 ≃ Fin 5} {c : ℕ} (h0 : e 0 = 0) (hf : FitsC c (reindex P e false)) (hc : orderC c = true)
    (order : ∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
      ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩) : e = Equiv.refl _ := by
  -- the renamed run is the run of the table
  have link : ∀ j q T, P.multiStep (Machine.init []) j = some ⟨some q, T⟩ → staC c j < 5 → (e q).val = staC c j := by
    intro j q T h hs
    obtain ⟨q', T', h1, h2⟩ := staC_run hf hs
    have h3 := reindex_multi P e false (Machine.init []) j
    rw [reindex_init e h0 false, h, h1] at h3
    simp only [Option.map_some, orientCfg, Option.some.injEq, Cfg.mk.injEq] at h3
    rw [← h2, h3.1]
  have one : ∀ k : Fin 5, 0 < k.val → k.val < 4 → (∀ m < k, e m = m) → e k = k := by
    intro k k0 k4 hm
    have h1 := List.all_eq_true.mp hc k.val (by simp; omega)
    obtain ⟨t, ht, h1⟩ := List.any_eq_true.mp h1
    have ht := List.mem_range.mp ht
    simp only [firstC, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h1
    obtain ⟨h1, h2⟩ := h1
    have h1 := Nat.eq_of_beq_eq_true h1
    obtain ⟨q, T, h3, h4⟩ := staC_run hf (show staC c t < 5 by omega)
    -- the state of `P` at step `t`
    have h5 := reindex_multi P e false (Machine.init []) t
    rw [reindex_init e h0 false, h3] at h5
    obtain ⟨⟨r, U⟩, h6, h7⟩ := Option.map_eq_some_iff.mp h5.symm
    simp only [orientCfg, Cfg.mk.injEq] at h7
    cases r with
    | none => cases h7.1
    | some r =>
      have hr : e r = k := by
        have : e r = q := by simpa using h7.1
        rw [this]; exact Fin.ext (h4.trans h1)
      have hkr : k ≤ r := by
        by_contra hlt
        have := hm r (not_le.mp hlt)
        rw [this] at hr
        exact hlt (le_of_eq hr.symm)
      rcases eq_or_lt_of_le hkr with rfl | hlt
      · exact hr
      · obtain ⟨i, hi, V, hV⟩ := order t (by omega) r U h6 k hlt
        have h8 := h2 i hi
        rw [Nat.blt_eq] at h8
        have h9 := link i k V hV (by omega)
        have h10 := hm (e k) (by rw [Fin.lt_def]; omega)
        exact absurd (e.injective h10) (by intro h; rw [h] at h9; omega)
  have e1 : e 1 = 1 := one 1 (by decide) (by decide) (by intro m hm; obtain rfl : m = 0 := by omega
                                                         exact h0)
  have e2 : e 2 = 2 := one 2 (by decide) (by decide) (by intro m hm; obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
                                                         exacts [h0, e1])
  have e3 : e 3 = 3 := one 3 (by decide) (by decide) (by intro m hm; obtain rfl | rfl | rfl : m = 0 ∨ m = 1 ∨ m = 2 := by omega
                                                         exacts [h0, e1, e2])
  have e4 : e 4 = 4 := by
    have h := e.injective.ne (show (4 : Fin 5) ≠ 0 by decide)
    have h' := e.injective.ne (show (4 : Fin 5) ≠ 1 by decide)
    have h'' := e.injective.ne (show (4 : Fin 5) ≠ 2 by decide)
    have h''' := e.injective.ne (show (4 : Fin 5) ≠ 3 by decide)
    rw [h0] at h; rw [e1] at h'; rw [e2] at h''; rw [e3] at h'''
    omega
  ext q
  fin_cases q
  · simp [h0]
  · simp [e1]
  · simp [e2]
  · simp [e3]
  · simp [e4]

/-- The form of a slice hypothesis. -/
theorem step_of {cs : List ℕ} (tree : ∀ c ∈ cs, TreeR (n := 5) 47176865 (tabC c)) (ho : openC.all orderC = true)
    {P : Machine (Fin 2) (Fin 5)} (start : ∃ c ∈ cs, FitsC c P)
    (alive : (∃ q T, P.multiStep (Machine.init []) 47176870 = some ⟨some q, T⟩) ∨
      (∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩) ∧ ∃ q d, P q 0 = some (some 0, Stmt.write 0 d))
    (order : ∀ j ≤ 47176866, ∀ q (T : Tape (Fin 2)), P.multiStep (Machine.init []) j = some ⟨some q, T⟩ →
      ∀ r < q, ∃ i < j, ∃ U : Tape (Fin 2), P.multiStep (Machine.init []) i = some ⟨some r, U⟩)
    (hx : ∀ c ∈ openC, FitsC c P → RegCert P) : RegCert P := by
  have live : ∃ q T, P.multiStep (Machine.init []) 47176866 = some ⟨some q, T⟩ := by
    rcases alive with h | h
    · exact alive_mono (by decide) h
    · exact h.1
  obtain ⟨c, hc, hf⟩ := start
  rcases tree c hc P (matches_tabC hf) with h | h | ⟨e, h0, d, hd, he⟩
  · obtain ⟨q, T, h'⟩ := live
    have h : P.multiStep (Machine.init []) 47176866 = none := h
    rw [h] at h'
    cases h'
  · exact h
  · refine hx d hd ?_
    obtain rfl := name_eq h0 he (List.all_eq_true.mp ho d hd) order
    have hr : reindex P (Equiv.refl _) false = P := by
      funext q a
      simp only [reindex, Equiv.refl_symm, Equiv.refl_apply]
      cases P q a with
      | none => rfl
      | some x => obtain ⟨u, b, d⟩ := x; cases u <;> cases d <;> rfl
    rwa [hr] at he

/-- Start tables: open entries, lane code and base-21 code belong together. -/
theorem tree_of {ss : List (ℕ × ℕ)} (h : ∀ s ∈ ss, BB5.Engine.okA (s.1, 1, s.2)) {cs : List ℕ}
    (hc : ∀ c ∈ cs, ∃ s ∈ ss, BB5.Engine.enc (tabC c) = BB5.Lane.lane 96 s.2 0 % 2 ^ 84 ∧ (holes (tabC c)).card ≤ s.1) :
    ∀ c ∈ cs, TreeR (n := 5) 47176865 (tabC c) := by
  intro c hcs
  obtain ⟨s, hs, h1, h2⟩ := hc c hcs
  exact h s hs 0 Nat.one_pos _ h1 h2

end BB5.Final

/-! Accelerated runs of a partial table: directed configurations, blocks of cells, run-length half tapes.
A sweep over a run of equal blocks is one step of the checker. Step counts are exact. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

abbrev HT := ListBlank Symbol

/-- Directed configuration: the head reads the first cell of `a` (ahead), `o` is the half tape behind it.
`d = true`: the machine faces left. -/
structure DC where
  d : Bool
  q : Fin 5
  a : HT
  o : HT

def DC.view (c : DC) : Cfg Symbol (Fin 5) :=
  if c.d then ⟨some c.q, ⟨c.a.head, c.a.tail, c.o⟩⟩ else ⟨some c.q, ⟨c.a.head, c.o, c.a.tail⟩⟩

theorem view_turn (d : Bool) (q : Fin 5) (x : Symbol) (a o : HT) :
    (DC.mk (!d) q (a.cons x) o).view = (DC.mk d q (o.cons x) a).view := by
  cases d <;> simp [DC.view]

/-- `n` steps lead from `c` to `c'`, for every machine that extends the table. -/
def Go (tb : Program 5) (n : ℕ) (c c' : DC) : Prop :=
  ∀ M : MachineOf 5, Matches M tb → M.multiStep c.view n = some c'.view

theorem multi_add (M : MachineOf 5) (c : Cfg Symbol (Fin 5)) (i j : ℕ) :
    M.multiStep c (i + j) = (M.multiStep c i).bind fun c' => M.multiStep c' j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Machine.multiStep_succ, ih]
    cases M.multiStep c i with
    | none => rfl
    | some c' => simp [Machine.multiStep_succ]

variable {tb : Program 5}

theorem Go.refl (c : DC) : Go tb 0 c c := fun _ _ => rfl

theorem Go.trans {n m : ℕ} {c c' c'' : DC} (h : Go tb n c c') (h' : Go tb m c' c'') : Go tb (n + m) c c'' := by
  intro M hM
  rw [multi_add, h M hM, Option.bind_some, h' M hM]

theorem Go.of_view {n : ℕ} {c c' d d' : DC} (h : Go tb n c c') (e : d.view = c.view) (e' : d'.view = c'.view) :
    Go tb n d d' := by
  intro M hM
  rw [e, e', h M hM]

theorem go_one {d : Bool} {q : Fin 5} {a o : HT} {m : Move 5} (h : tb.get (q, a.head) = some m) :
    Go tb 1 ⟨d, q, a, o⟩ (if m.left = d then ⟨d, m.state, a.tail, o.cons m.write⟩
      else ⟨!d, m.state, o, a.tail.cons m.write⟩) := by
  intro M hM
  have he : M q a.head = m.command := ongoing_command M (q, a.head) m (hM _ _ h)
  rw [Machine.multiStep_one]
  obtain ⟨q', b, l⟩ := m
  cases d <;> cases l <;>
    simp [DC.view, Machine.step, he, Move.command, Tape.write, Tape.move]

/- ### One block -/

abbrev app (u : List Symbol) (X : HT) : HT := ListBlank.append u X

inductive Out
  | stop (q : Fin 5) (x : Symbol) (s : ℕ)
  | go (t : Bool) (q : Fin 5) (u : List Symbol) (s : ℕ)
  | bad

/-- Entry `d - 1` as a move; `0` is a missing entry. -/
def mvOf (d : ℕ) : Option (Move 5) :=
  Nat.rec none (fun e _ => some ⟨Fin.ofNat 5 (Nat.div e 4), Fin.ofNat 2 (Nat.div e 2), Nat.beq (Nat.mod e 2) 0⟩) d

/-- Table from its code: base 21, digit `2 q + a` is 0 (missing) or 1 + 4 next + 2 write + (1 = right). -/
def look (T : ℕ) (q : Fin 5) (x : Symbol) : Option (Move 5) :=
  mvOf (Nat.mod (Nat.div T (Nat.pow 21 (Nat.add (Nat.mul 2 q.val) x.val))) 21)

/-- `T` is the code of `tb`. -/
def Code (tb : Program 5) (T : ℕ) : Prop := ∀ q x, tb.get (q, x) = look T q x

def same (d l : Bool) : Bool := match d with | true => l | false => !l

theorem same_iff {d l : Bool} : same d l = true ↔ l = d := by cases d <;> cases l <;> simp [same]

/-- The run inside one block: `near` is the visited part (nearest first), `far` begins at the head. -/
def mic (T : ℕ) (d : Bool) : ℕ → Fin 5 → List Symbol → List Symbol → ℕ → Out
  | 0, _, _, _, _ => .bad
  | _ + 1, q, near, [], s => .go true q near s
  | f + 1, q, near, x :: far, s =>
    match look T q x with
    | none => .stop q x s
    | some m =>
      bif same d m.left then mic T d f m.state (m.write :: near) far (Nat.succ s)
      else match near with
        | [] => .go false m.state (m.write :: far) (Nat.succ s)
        | y :: near => mic T d f m.state near (y :: m.write :: far) (Nat.succ s)

/-- What the block run says about the tape. -/
def Good (tb : Program 5) (d : Bool) (q : Fin 5) (near far : List Symbol) (s : ℕ) : Out → Prop
  | .bad => True
  | .stop q' x s' => ∃ n, s' = s + n ∧ ∀ X Y, ∃ c, Go tb n ⟨d, q, app far X, app near Y⟩ c ∧
      c.q = q' ∧ c.a.head = x ∧ tb.get (q', x) = none
  | .go true q' u s' => u.length = near.length + far.length ∧ ∃ n, s' = s + n ∧
      ∀ X Y, Go tb n ⟨d, q, app far X, app near Y⟩ ⟨d, q', X, app u Y⟩
  | .go false q' u s' => u.length = near.length + far.length ∧ ∃ n, s' = s + n ∧
      ∀ X Y, Go tb n ⟨d, q, app far X, app near Y⟩ ⟨!d, q', Y, app u X⟩

theorem Good.step {d : Bool} {q q' : Fin 5} {near far near' far' : List Symbol} {s : ℕ} {r : Out}
    (hl : near'.length + far'.length = near.length + far.length)
    (h1 : ∀ X Y, Go tb 1 ⟨d, q, app far X, app near Y⟩ ⟨d, q', app far' X, app near' Y⟩)
    (h : Good tb d q' near' far' (Nat.succ s) r) : Good tb d q near far s r := by
  rcases r with ⟨p, x, s'⟩ | ⟨t, p, u, s'⟩ | _
  · obtain ⟨n, rfl, hn⟩ := h
    refine ⟨1 + n, by omega, fun X Y => ?_⟩
    obtain ⟨c, hc, hr⟩ := hn X Y
    exact ⟨c, (h1 X Y).trans hc, hr⟩
  · cases t
    · obtain ⟨hu, n, rfl, hn⟩ := h
      exact ⟨hu.trans hl, 1 + n, by omega, fun X Y => (h1 X Y).trans (hn X Y)⟩
    · obtain ⟨hu, n, rfl, hn⟩ := h
      exact ⟨hu.trans hl, 1 + n, by omega, fun X Y => (h1 X Y).trans (hn X Y)⟩
  · trivial

theorem mic_good {T : ℕ} (hT : Code tb T) (d : Bool) : ∀ (f : ℕ) (q : Fin 5) (near far : List Symbol) (s : ℕ),
    Good tb d q near far s (mic T d f q near far s) := by
  intro f
  induction f with
  | zero => intros; trivial
  | succ f ih =>
    intro q near far s
    cases far with
    | nil => exact ⟨by simp, 0, rfl, fun X Y => Go.refl _⟩
    | cons x far =>
      unfold mic
      rw [← hT q x]
      cases hget : tb.get (q, x) with
      | none => exact ⟨0, rfl, fun X Y => ⟨_, Go.refl _, rfl, by simp [app, ListBlank.append], hget⟩⟩
      | some m =>
        have one : ∀ X Y, Go tb 1 ⟨d, q, app (x :: far) X, app near Y⟩ (if m.left = d then ⟨d, m.state, app far X,
            app (m.write :: near) Y⟩ else ⟨!d, m.state, app near Y, app (m.write :: far) X⟩) := by
          intro X Y
          have := go_one (tb := tb) (d := d) (q := q) (a := app (x :: far) X) (o := app near Y) (m := m)
            (by simpa [app, ListBlank.append] using hget)
          simpa [app, ListBlank.append] using this
        dsimp only
        by_cases hd : m.left = d
        · rw [show same d m.left = true from same_iff.mpr hd, cond_true]
          refine Good.step (by simp; omega) (fun X Y => ?_) (ih _ _ _ _)
          simpa only [hd, if_true] using one X Y
        · rw [show same d m.left = false from Bool.eq_false_iff.mpr fun h => hd (same_iff.mp h), cond_false]
          cases near with
          | nil =>
            refine ⟨by simp, 1, rfl, fun X Y => ?_⟩
            have := one X Y
            simp only [hd, if_false] at this
            exact this
          | cons y near =>
            refine Good.step (by simp; omega) (fun X Y => ?_) (ih _ _ _ _)
            have := one X Y
            simp only [hd, if_false] at this
            refine this.of_view rfl ?_
            exact (view_turn d m.state y (app near Y) (app (m.write :: far) X)).symm

/- ### Run-length half tapes -/

def bits : ℕ → ℕ → List Symbol
  | 0, _ => []
  | b + 1, w => ⟨w % 2, Nat.mod_lt _ (by decide)⟩ :: bits b (w / 2)

def enc : List Symbol → ℕ
  | [] => 0
  | x :: u => Nat.add (Nat.mul 2 (enc u)) x.val

theorem bits_enc : ∀ u : List Symbol, bits u.length (enc u) = u := by
  intro u
  induction u with
  | nil => rfl
  | cons x u ih =>
    have hx := x.isLt
    have h1 : (enc (x :: u)) % 2 = x.val := by simp only [enc, Nat.add_eq, Nat.mul_eq]; omega
    have h2 : (enc (x :: u)) / 2 = enc u := by simp only [enc, Nat.add_eq, Nat.mul_eq]; omega
    simp only [List.length_cons, bits, h2, ih]
    congr 1
    exact Fin.ext h1

/-- `n` copies of `u` in front of `X`. -/
def rep (u : List Symbol) : ℕ → HT → HT
  | 0, X => X
  | n + 1, X => app u (rep u n X)

theorem rep_add (u : List Symbol) (n m : ℕ) (X : HT) : rep u (n + m) X = rep u n (rep u m X) := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [show n + 1 + m = (n + m) + 1 by omega, rep, ih, rep]

theorem rep_blank (b n : ℕ) : rep (bits b 0) n (ListBlank.mk []) = ListBlank.mk [] := by
  have h1 : ∀ b, app (bits b 0) (ListBlank.mk []) = ListBlank.mk ([] : List Symbol) := by
    intro b
    induction b with
    | zero => rfl
    | succ b ih =>
      simp only [bits, app, ListBlank.append] at ih ⊢
      rw [show (0 : ℕ) / 2 = 0 from rfl, ih]
      exact ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))
  induction n with
  | zero => rfl
  | succ n ih => rw [rep, ih, h1]

/-- A half tape: runs of `c + z v` equal blocks `w`; the end is blank or unknown. -/
inductive Run
  | blank
  | rest
  | cons (w c v : ℕ) (t : Run)

def Run.dec (b : ℕ) (z : ℕ → ℕ) (e : HT) : Run → HT
  | .blank => ListBlank.mk []
  | .rest => e
  | .cons w c v t => rep (bits b w) (c + z v) (t.dec b z e)

def push (w c v : ℕ) : Run → Run
  | .blank => bif Nat.beq w 0 then .blank else .cons w c v .blank
  | .rest => .cons w c v .rest
  | .cons w' c' v' t => bif Nat.beq w w' then
      (bif Nat.beq v 0 then .cons w (Nat.add c c') v' t
       else bif Nat.beq v' 0 then .cons w (Nat.add c c') v t else .cons w c v (.cons w' c' v' t))
    else .cons w c v (.cons w' c' v' t)

theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := by simp

theorem dec_push (b : ℕ) (z : ℕ → ℕ) (hz : z 0 = 0) (e : HT) (w c v : ℕ) (t : Run) :
    (push w c v t).dec b z e = rep (bits b w) (c + z v) (t.dec b z e) := by
  cases t with
  | blank =>
    cases h : Nat.beq w 0
    · simp only [push, h, cond_false]
      rfl
    · simp only [push, h, cond_true]
      obtain rfl := beq_iff.mp h
      exact (rep_blank b _).symm
  | rest => rfl
  | cons w' c' v' t =>
    cases h : Nat.beq w w'
    · simp only [push, h, cond_false]
      rfl
    · obtain rfl := beq_iff.mp h
      cases h1 : Nat.beq v 0
      · cases h2 : Nat.beq v' 0
        · simp only [push, h, h1, h2, cond_true, cond_false]
          rfl
        · obtain rfl := beq_iff.mp h2
          simp only [push, h, h1, h2, cond_true, cond_false, Run.dec, Nat.add_eq, hz, ← rep_add]
          congr 1
          omega
      · obtain rfl := beq_iff.mp h1
        simp only [push, h, h1, cond_true, Run.dec, Nat.add_eq, hz, ← rep_add]
        congr 1
        omega

end BB5.Late

/-! The accelerated run: macro steps, sweeps, verified shift rules, and the theorem for late halters. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

/-! Evaluation helpers for the kernel: each equals plain application. -/

def frc {α : Type} (x : ℕ) (f : ℕ → α) : α := Nat.rec (f 0) (fun m _ => f (Nat.succ m)) x

theorem frc_eq {α : Type} (x : ℕ) (f : ℕ → α) : frc x f = f x := by cases x <;> rfl

def frb {α : Type} (d : Bool) (f : Bool → α) : α := match d with | true => f true | false => f false

theorem frb_eq {α : Type} (d : Bool) (f : Bool → α) : frb d f = f d := by cases d <;> rfl

def frq {α : Type} (q : Fin 5) (f : Fin 5 → α) : α := frc q.val fun n => f (Fin.ofNat 5 n)

theorem frq_eq {α : Type} (q : Fin 5) (f : Fin 5 → α) : frq q f = f q := by
  rw [frq, frc_eq]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt q.isLt)

/-- Evaluate the first run. -/
def frr {α : Type} (A : Run) (f : Run → α) : α :=
  match A with
  | .blank => f .blank
  | .rest => f .rest
  | .cons w c v t => frc w fun w => frc c fun c => f (.cons w c v t)

theorem frr_eq {α : Type} (A : Run) (f : Run → α) : frr A f = f A := by
  cases A <;> simp only [frr, frc_eq]

/-- Evaluate all runs. -/
def deep {α : Type} : Run → (Run → α) → α
  | .blank, f => f .blank
  | .rest, f => f .rest
  | .cons w c v t, f => frc w fun w => frc c fun c => deep t fun t => f (.cons w c v t)

theorem deep_eq {α : Type} (A : Run) (f : Run → α) : deep A f = f A := by
  induction A generalizing f with
  | blank => rfl
  | rest => rfl
  | cons w c v t ih => simp only [deep, frc_eq, ih]

/-! Macro steps -/

abbrev Log := List (ℕ × ℕ)

inductive Res
  | stop (q : Fin 5) (x : Symbol) (st : ℕ) (log : Log)
  | run (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log)
  | bad

def logSum (z : ℕ → ℕ) : Log → ℕ
  | [] => 0
  | (s, v) :: l => s * z v + logSum z l

def dcOf (b : ℕ) (z : ℕ → ℕ) (E : Bool → HT) (d : Bool) (q : Fin 5) (A O : Run) : DC :=
  ⟨d, q, A.dec b z (E d), O.dec b z (E !d)⟩

def Res.Ok (tb : Program 5) (b : ℕ) (z : ℕ → ℕ) (E : Bool → HT) (c : DC) (st : ℕ) (log : Log) : Res → Prop
  | .bad => True
  | .stop q x st' log' => ∃ n c', st' + logSum z log' = st + logSum z log + n ∧ Go tb n c c' ∧ c'.q = q ∧
      c'.a.head = x ∧ tb.get (q, x) = none
  | .run d q A O st' log' => ∃ n, st' + logSum z log' = st + logSum z log + n ∧ Go tb n c (dcOf b z E d q A O)

def pop (w c v : ℕ) (t : Run) : Run :=
  bif Nat.beq c 1 && Nat.beq v 0 then t else .cons w (Nat.pred c) v t

def mstep (T b F : ℕ) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log) : Res :=
  match A with
  | .rest => .bad
  | .blank =>
    match mic T d F q [] (bits b 0) 0 with
    | .bad => .bad
    | .stop q x s => .stop q x (Nat.add st s) log
    | .go true q' u s => .run d q' .blank (push (enc u) 1 0 O) (Nat.add st s) log
    | .go false q' u s => .run (!d) q' O (push (enc u) 1 0 .blank) (Nat.add st s) log
  | .cons w c v t =>
    match mic T d F q [] (bits b w) 0 with
    | .bad => .bad
    | .stop q x s => bif Nat.beq c 0 then .bad else .stop q x (Nat.add st s) log
    | .go true q' u s =>
      bif Nat.beq q'.val q.val then
        .run d q t (push (enc u) c v O) (Nat.add st (Nat.mul s c)) (bif Nat.beq v 0 then log else (s, v) :: log)
      else bif Nat.beq c 0 then .bad else .run d q' (pop w c v t) (push (enc u) 1 0 O) (Nat.add st s) log
    | .go false q' u s =>
      bif Nat.beq c 0 then .bad else .run (!d) q' O (push (enc u) 1 0 (pop w c v t)) (Nat.add st s) log

section Sound

variable {tb : Program 5} {T : ℕ}

theorem bits_length : ∀ b w, (bits b w).length = b := by
  intro b
  induction b with
  | zero => intro; rfl
  | succ b ih => intro w; simp [bits, ih]

theorem app_nil (X : HT) : app [] X = X := rfl

theorem dec_pop {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) {e : HT} {w c v : ℕ} {t : Run} (hc : c ≠ 0) :
    (Run.cons w c v t).dec b z e = app (bits b w) ((pop w c v t).dec b z e) := by
  unfold pop
  cases h : (Nat.beq c 1 && Nat.beq v 0)
  · rw [cond_false]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc
    simp only [Run.dec, Nat.pred_succ]
    rw [show c.succ + z v = (c + z v) + 1 by omega, rep]
  · rw [cond_true]
    rw [Bool.and_eq_true] at h
    obtain rfl := beq_iff.mp h.1
    obtain rfl := beq_iff.mp h.2
    simp only [Run.dec, hz, rep]

theorem rep_one (u : List Symbol) (X : HT) : rep u 1 X = app u X := rfl

/-- a sweep -/
theorem go_sweep {d : Bool} {q : Fin 5} {w u : List Symbol} {s : ℕ}
    (h : ∀ X Y, Go tb s ⟨d, q, app w X, Y⟩ ⟨d, q, X, app u Y⟩) : ∀ (n : ℕ) (X Y : HT),
    Go tb (s * n) ⟨d, q, rep w n X, Y⟩ ⟨d, q, X, rep u n Y⟩ := by
  intro n
  induction n with
  | zero => intro X Y; exact Go.refl _
  | succ n ih =>
    intro X Y
    have h1 := (h (rep w n X) Y).trans (ih X (app u Y))
    rw [show s * (n + 1) = s + s * n by ring]
    refine h1.of_view rfl ?_
    rw [show rep u (n + 1) Y = rep u n (app u Y) by rw [rep_add, rep_one]]

theorem mic_go (hT : Code tb T) {d : Bool} {F : ℕ} {q q' : Fin 5} {b w : ℕ} {t : Bool} {u : List Symbol} {s : ℕ}
    (h : mic T d F q [] (bits b w) 0 = .go t q' u s) : bits b (enc u) = u ∧
    ∀ X Y, Go tb s ⟨d, q, app (bits b w) X, Y⟩ (if t then ⟨d, q', X, app u Y⟩ else ⟨!d, q', Y, app u X⟩) := by
  have hg := mic_good hT d F q [] (bits b w) 0
  rw [h] at hg
  have hb : u.length = b → bits b (enc u) = u := fun e => by subst e; exact bits_enc u
  cases t
  · obtain ⟨hl, n, rfl, hn⟩ := hg
    rw [bits_length, List.length_nil, Nat.zero_add] at hl
    exact ⟨hb hl, fun X Y => by simpa [app_nil] using hn X Y⟩
  · obtain ⟨hl, n, rfl, hn⟩ := hg
    rw [bits_length, List.length_nil, Nat.zero_add] at hl
    exact ⟨hb hl, fun X Y => by simpa [app_nil] using hn X Y⟩

theorem mic_stop (hT : Code tb T) {d : Bool} {F : ℕ} {q q' : Fin 5} {b w : ℕ} {x : Symbol} {s : ℕ}
    (h : mic T d F q [] (bits b w) 0 = .stop q' x s) :
    ∀ X Y, ∃ c, Go tb s ⟨d, q, app (bits b w) X, Y⟩ c ∧ c.q = q' ∧ c.a.head = x ∧ tb.get (q', x) = none := by
  have hg := mic_good hT d F q [] (bits b w) 0
  rw [h] at hg
  obtain ⟨n, rfl, hn⟩ := hg
  exact fun X Y => by simpa [app_nil] using hn X Y

theorem mstep_ok (hT : Code tb T) {b F : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ)
    (log : Log) : (mstep T b F d q A O st log).Ok tb b z E (dcOf b z E d q A O) st log := by
  cases A with
  | rest => trivial
  | blank =>
    have hbl : (Run.blank).dec b z (E d) = app (bits b 0) ((Run.blank).dec b z (E d)) := (rep_blank b 1).symm
    unfold mstep
    dsimp only
    cases h : mic T d F q [] (bits b 0) 0 with
    | bad => trivial
    | stop q' x s =>
      obtain ⟨c, hc, hr⟩ := mic_stop hT h ((Run.blank).dec b z (E d)) (O.dec b z (E !d))
      refine ⟨s, c, by simp only [Nat.add_eq]; omega, ?_, hr⟩
      rw [dcOf, hbl]
      exact hc
    | go t q' u s =>
      obtain ⟨hu, hg⟩ := mic_go hT h
      have hg := hg ((Run.blank).dec b z (E d)) (O.dec b z (E !d))
      rw [← hbl] at hg
      cases t
      · refine ⟨s, by simp only [Nat.add_eq]; omega, hg.of_view rfl ?_⟩
        simp only [dcOf, dec_push b z hz, hu, hz, Nat.add_zero, rep_one, Bool.not_not, Bool.false_eq_true, if_false]
      · refine ⟨s, by simp only [Nat.add_eq]; omega, hg.of_view rfl ?_⟩
        simp only [dcOf, dec_push b z hz, hu, hz, Nat.add_zero, rep_one, if_true]
  | cons w c v t =>
    unfold mstep
    dsimp only
    cases h : mic T d F q [] (bits b w) 0 with
    | bad => trivial
    | stop q' x s =>
      dsimp only
      cases h0 : Nat.beq c 0
      · have hc0 : c ≠ 0 := fun e => by simp [beq_iff.mpr e] at h0
        rw [cond_false]
        obtain ⟨c', hc, hr⟩ := mic_stop hT h ((pop w c v t).dec b z (E d)) (O.dec b z (E !d))
        refine ⟨s, c', by simp only [Nat.add_eq]; omega, ?_, hr⟩
        rw [dcOf, dec_pop hz hc0]
        exact hc
      · trivial
    | go p q' u s =>
      obtain ⟨hu, hg⟩ := mic_go hT h
      cases p
      · dsimp only
        cases h0 : Nat.beq c 0
        · have hc0 : c ≠ 0 := fun e => by simp [beq_iff.mpr e] at h0
          rw [cond_false]
          have hg := hg ((pop w c v t).dec b z (E d)) (O.dec b z (E !d))
          rw [← dec_pop hz hc0] at hg
          refine ⟨s, by simp only [Nat.add_eq]; omega, hg.of_view rfl ?_⟩
          simp only [dcOf, dec_push b z hz, hu, hz, Nat.add_zero, rep_one, Bool.not_not, Bool.false_eq_true, if_false]
        · trivial
      · dsimp only
        cases hq : Nat.beq q'.val q.val
        · rw [cond_false]
          cases h0 : Nat.beq c 0
          · have hc0 : c ≠ 0 := fun e => by simp [beq_iff.mpr e] at h0
            rw [cond_false]
            have hg := hg ((pop w c v t).dec b z (E d)) (O.dec b z (E !d))
            rw [← dec_pop hz hc0] at hg
            refine ⟨s, by simp only [Nat.add_eq]; omega, hg.of_view rfl ?_⟩
            simp only [dcOf, dec_push b z hz, hu, hz, Nat.add_zero, rep_one, if_true]
          · trivial
        · rw [cond_true]
          obtain rfl : q' = q := Fin.ext (beq_iff.mp hq)
          have hs := go_sweep (fun X Y => by simpa only [if_true] using hg X Y) (c + z v) (t.dec b z (E d))
            (O.dec b z (E !d))
          refine ⟨s * (c + z v), ?_, hs.of_view rfl ?_⟩
          · cases hv : Nat.beq v 0
            · simp only [cond_false, logSum, Nat.add_eq, Nat.mul_eq]
              ring
            · obtain rfl := beq_iff.mp hv
              simp only [cond_true, Nat.add_eq, Nat.mul_eq, hz]
              ring
          · simp only [dcOf, dec_push b z hz, hu]

/-- Drop empty runs, merge equal neighbours. -/
def norm : Run → Run
  | .blank => .blank
  | .rest => .rest
  | .cons w c v t => bif Nat.beq c 0 && Nat.beq v 0 then norm t else push w c v (norm t)

theorem dec_norm {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) {e : HT} (A : Run) : (norm A).dec b z e = A.dec b z e := by
  induction A with
  | blank => rfl
  | rest => rfl
  | cons w c v t ih =>
    unfold norm
    cases h : (Nat.beq c 0 && Nat.beq v 0)
    · rw [cond_false, dec_push b z hz, ih]; rfl
    · rw [cond_true, ih]
      rw [Bool.and_eq_true] at h
      obtain rfl := beq_iff.mp h.1
      obtain rfl := beq_iff.mp h.2
      simp only [Run.dec, hz, rep]

/-! Shift rules -/

def getN : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n + 1 => getN l n

/-- `(d, q, A, O)` with counts `p v + z v` turns into the same shape with counts `r v + z v`, for all `z`;
runs without a variable (`v = 0`) keep their count. -/
structure Rule where
  d : Bool
  q : Fin 5
  A : Run
  O : Run
  p : List ℕ
  r : List ℕ
  st : ℕ
  log : Log
  fuel : ℕ

def Run.sub (f : ℕ → ℕ) : Run → Run
  | .blank => .blank
  | .rest => .rest
  | .cons w c v t => .cons w (bif Nat.beq v 0 then c else f v) v (t.sub f)

def Run.conc (f : ℕ → ℕ) : Run → Run
  | .blank => .blank
  | .rest => .rest
  | .cons w c v t => .cons w (bif Nat.beq v 0 then c else f v) 0 (t.conc f)

def Run.plug : Run → Run → Run
  | .blank, _ => .blank
  | .rest, X => X
  | .cons w c v t, X => .cons w c v (t.plug X)

def Run.eqb : Run → Run → Bool
  | .blank, .blank => true
  | .rest, .rest => true
  | .cons w c v t, .cons w' c' v' t' => Nat.beq w w' && Nat.beq c c' && Nat.beq v v' && t.eqb t'
  | _, _ => false

def Log.eqb : Log → Log → Bool
  | [], [] => true
  | (s, v) :: l, (s', v') :: l' => Nat.beq s s' && Nat.beq v v' && Log.eqb l l'
  | _, _ => false

theorem Run.eqb_eq : ∀ {A B : Run}, A.eqb B = true → A = B := by
  intro A
  induction A with
  | blank => intro B h; cases B <;> simp_all [Run.eqb]
  | rest => intro B h; cases B <;> simp_all [Run.eqb]
  | cons w c v t ih =>
    intro B h
    cases B with
    | blank => simp [Run.eqb] at h
    | rest => simp [Run.eqb] at h
    | cons w' c' v' t' =>
      simp only [Run.eqb, Bool.and_eq_true, beq_iff] at h
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, h⟩ := h
      rw [ih h]

theorem Log.eqb_eq : ∀ {A B : Log}, Log.eqb A B = true → A = B := by
  intro A
  induction A with
  | nil => intro B h; cases B <;> simp_all [Log.eqb]
  | cons x t ih =>
    intro B h
    cases B with
    | nil => simp [Log.eqb] at h
    | cons y t' =>
      simp only [Log.eqb, Bool.and_eq_true, beq_iff] at h
      obtain ⟨⟨h1, h2⟩, h⟩ := h
      rw [ih h, show x = y from Prod.ext h1 h2]

/-- Remainder of `N` after the shape `S` with counts `g`. -/
def mat (g : ℕ → ℕ) : Run → Run → Option Run
  | .blank, .blank => some .blank
  | .rest, N => some N
  | .cons w c v t, .cons w' c' v' t' =>
    bif Nat.beq w w' && Nat.beq v' 0 && Nat.beq c' (bif Nat.beq v 0 then c else g v) then mat g t t' else none
  | _, _ => none

theorem mat_dec {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) {g : ℕ → ℕ} {e : HT} : ∀ {S N X : Run}, mat g S N = some X →
    N.dec b z e = (S.conc g).dec b z (X.dec b z e) := by
  intro S
  induction S with
  | blank =>
    intro N X h
    cases N with
    | blank => rfl
    | rest => simp [mat] at h
    | cons w' c' v' t' => simp [mat] at h
  | rest =>
    intro N X h
    have : N = X := by cases N <;> simpa [mat] using h
    rw [this]; rfl
  | cons w c v t ih =>
    intro N X h
    cases N with
    | blank => simp [mat] at h
    | rest => simp [mat] at h
    | cons w' c' v' t' =>
      unfold mat at h
      cases hc : (Nat.beq w w' && Nat.beq v' 0 && Nat.beq c' (bif Nat.beq v 0 then c else g v))
      · rw [hc] at h; cases h
      · rw [hc, cond_true] at h
        simp only [Bool.and_eq_true, beq_iff] at hc
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
        simp only [Run.dec, Run.conc, ih h, hz]

theorem plug_dec {b : ℕ} {z : ℕ → ℕ} {e : HT} {X S : Run} :
    (Run.plug S X).dec b z e = S.dec b z (X.dec b z e) := by
  induction S with
  | blank => rfl
  | rest => rfl
  | cons w c v t ih => simp only [Run.plug, Run.dec, ih]

theorem sub_conc {b : ℕ} {z z' f g : ℕ → ℕ} (hz : z 0 = 0) (hz' : z' 0 = 0) (h : ∀ v, f v + z v = g v) {e : HT}
    {S : Run} : (S.sub f).dec b z e = (S.conc g).dec b z' e := by
  induction S with
  | blank => rfl
  | rest => rfl
  | cons w c v t ih =>
    simp only [Run.sub, Run.conc, Run.dec, ih, hz']
    congr 1
    cases hv : Nat.beq v 0
    · simp only [cond_false]
      have := h v
      omega
    · obtain rfl := beq_iff.mp hv
      simp only [cond_true, hz]

def Rule.Valid (tb : Program 5) (b : ℕ) (R : Rule) : Prop :=
  getN R.p 0 = 0 ∧ getN R.r 0 = 0 ∧ ∀ z : ℕ → ℕ, z 0 = 0 → ∀ E : Bool → HT, Go tb (R.st + logSum z R.log)
    (dcOf b z E R.d R.q (R.A.sub (getN R.p)) (R.O.sub (getN R.p)))
    (dcOf b z E R.d R.q (R.A.sub (getN R.r)) (R.O.sub (getN R.r)))

def tri (k : ℕ) : ℕ := k * (k - 1) / 2

theorem tri_succ (k : ℕ) : tri (k + 1) = tri k + k := by
  unfold tri
  cases k with
  | zero => rfl
  | succ k =>
    rw [show (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 1) * (k + 1 - 1) + 2 * (k + 1) by
      simp only [Nat.add_sub_cancel]; ring, Nat.add_mul_div_left _ _ (by decide)]

theorem tri_le (k : ℕ) : tri k ≤ k * (k - 1) := Nat.div_le_self _ _

/-- Total of `g v - p v` over `k` rounds. -/
def tot (k p r g : ℕ) : ℕ :=
  bif Nat.ble p r then Nat.add (Nat.mul k (Nat.sub g p)) (Nat.mul (tri k) (Nat.sub r p))
  else Nat.sub (Nat.mul k (Nat.sub g p)) (Nat.mul (tri k) (Nat.sub p r))

theorem tot_succ {k p r g : ℕ} (h1 : p ≤ g) (h2 : (k + 1) * p ≤ g + k * r) :
    tot (k + 1) p r g = (g - p) + tot k p r (r + g - p) := by
  obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h1
  unfold tot
  simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, tri_succ]
  rcases Nat.le_total p r with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    have : Nat.ble p (p + e) = true := Nat.ble_eq.mpr h
    rw [this, cond_true, cond_true, show p + y - p = y by omega, show p + e - p = e by omega,
      show p + e + (p + y) - p - p = e + y by omega]
    ring
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases Nat.eq_zero_or_pos e with rfl | he
    · have : Nat.ble (r + 0) r = true := Nat.ble_eq.mpr (by omega)
      rw [this, cond_true, cond_true]
      simp only [Nat.add_zero, Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.add_sub_cancel_left]
      ring
    · have : Nat.ble (r + e) r = false := by
        rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; omega
      rw [this, cond_false, cond_false, show r + e + y - (r + e) = y by omega, show r + e - r = e by omega,
        show r + (r + e + y) - (r + e) - (r + e) = y - e by omega]
      have hy : k * e ≤ y := by nlinarith
      cases k with
      | zero => simp [tri]
      | succ k =>
        obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hy
        have ht := tri_le (k + 1)
        simp only [Nat.add_sub_cancel] at ht
        have hx : (k + 1) * e + x - e = k * e + x := by
          rw [show (k + 1) * e + x = k * e + x + e by ring]; omega
        rw [hx]
        have h3 : tri (k + 1) * e ≤ (k + 1) * (k * e + x) := by nlinarith [Nat.mul_le_mul_right e ht]
        obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h3
        rw [hu, Nat.add_sub_cancel_left]
        rw [show (k + 1 + 1) * ((k + 1) * e + x) = (tri (k + 1) + (k + 1)) * e + ((k + 1) * e + x + u) by
          have : (k + 1 + 1) * ((k + 1) * e + x) = (k + 1) * (k * e + x) + (k + 1) * e + ((k + 1) * e + x) := by ring
          rw [this, hu]; ring]
        rw [Nat.add_sub_cancel_left]

theorem logSum_add (f g h : ℕ → ℕ) (e : ∀ v, h v = f v + g v) (l : Log) :
    logSum h l = logSum f l + logSum g l := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨s, v⟩ := x; simp only [logSum, ih, e]; ring

theorem logSum_zero (f : ℕ → ℕ) (e : ∀ v, f v = 0) (l : Log) : logSum f l = 0 := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨s, v⟩ := x; simp [logSum, ih, e]

theorem Rule.iter {b : ℕ} {R : Rule} (hR : R.Valid tb b) (z : ℕ → ℕ) (hz : z 0 = 0) (E : Bool → HT) :
    ∀ (k : ℕ) (g : ℕ → ℕ), g 0 = 0 →
    (∀ v, k = 0 ∨ getN R.p v ≤ g v ∧ k * getN R.p v ≤ g v + (k - 1) * getN R.r v) →
    Go tb (k * R.st + logSum (fun v => tot k (getN R.p v) (getN R.r v) (g v)) R.log)
      (dcOf b z E R.d R.q (R.A.conc g) (R.O.conc g))
      (dcOf b z E R.d R.q (R.A.conc fun v => g v + k * getN R.r v - k * getN R.p v)
        (R.O.conc fun v => g v + k * getN R.r v - k * getN R.p v)) := by
  obtain ⟨hp0, hr0, hR⟩ := hR
  intro k
  induction k with
  | zero =>
    intro g _ _
    rw [logSum_zero _ (fun v => by simp [tot, tri]), Nat.zero_mul]
    simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    exact Go.refl _
  | succ k ih =>
    intro g hg h
    have h' : ∀ v, getN R.p v ≤ g v ∧ (k + 1) * getN R.p v ≤ g v + k * getN R.r v := fun v => by
      rcases h v with h | h
      · omega
      · exact h
    let y : ℕ → ℕ := fun v => g v - getN R.p v
    have hy : y 0 = 0 := by simp [y, hg]
    have one := hR y hy E
    unfold dcOf at one
    rw [sub_conc (z' := z) (g := g) hy hz (fun v => by have := (h' v).1; simp only [y]; omega),
      sub_conc (z' := z) (g := g) hy hz (fun v => by have := (h' v).1; simp only [y]; omega),
      sub_conc (z' := z) (g := fun v => getN R.r v + g v - getN R.p v) hy hz
        (fun v => by have := (h' v).1; simp only [y]; omega),
      sub_conc (z' := z) (g := fun v => getN R.r v + g v - getN R.p v) hy hz
        (fun v => by have := (h' v).1; simp only [y]; omega)] at one
    have more := ih (fun v => getN R.r v + g v - getN R.p v) (by simp [hg, hp0, hr0]) (fun v => by
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exact Or.inl hk
      · right
        obtain ⟨h1, h2⟩ := h' v
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        generalize getN R.p v = p at *
        generalize getN R.r v = r at *
        generalize g v = c at *
        simp only [Nat.add_sub_cancel]
        have e1 : (j + 1 + 1) * p = j * p + p + p := by ring
        have e2 : (j + 1) * r = j * r + r := by ring
        have e3 : (j + 1) * p = j * p + p := by ring
        rw [e1, e2] at h2
        rw [e3]
        refine ⟨?_, by omega⟩
        rcases Nat.le_total p r with h | h
        · omega
        · have := Nat.mul_le_mul_left j h
          omega)
    have all := Go.trans one more
    have e : R.st + logSum y R.log + (k * R.st + logSum (fun v => tot k (getN R.p v) (getN R.r v)
        (getN R.r v + g v - getN R.p v)) R.log) =
        (k + 1) * R.st + logSum (fun v => tot (k + 1) (getN R.p v) (getN R.r v) (g v)) R.log := by
      rw [logSum_add y (fun v => tot k (getN R.p v) (getN R.r v) (getN R.r v + g v - getN R.p v))
        (fun v => tot (k + 1) (getN R.p v) (getN R.r v) (g v)) (fun v => tot_succ (h' v).1 (h' v).2)]
      ring
    rw [e] at all
    refine all.of_view rfl ?_
    have ef : (fun v => g v + (k + 1) * getN R.r v - (k + 1) * getN R.p v) =
        fun v => getN R.r v + g v - getN R.p v + k * getN R.r v - k * getN R.p v := by
      funext v
      obtain ⟨h1, h2⟩ := h' v
      rw [Nat.succ_mul, Nat.succ_mul]
      omega
    rw [ef]

end Sound

end BB5.Late

/-! The loop with rules, the certificate check, and what it says about a table with one missing entry. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

/-- Counts of the variable runs of the shape `S` in `N`, followed by `tl`; empty if the words differ. -/
def gath : Run → Run → List ℕ → List ℕ
  | .cons w _ v t, .cons w' c' _ t', tl =>
    bif Nat.beq w w' then (bif Nat.beq v 0 then gath t t' tl else c' :: gath t t' tl) else []
  | _, _, tl => tl

/-- How often the rule fits; `K` is the value so far. -/
def kOf : List ℕ → List ℕ → List ℕ → ℕ → ℕ
  | p :: ps, r :: rs, g :: gs, K => kOf ps rs gs (bif Nat.ble p r then K else
      bif Nat.ble p g then Nat.min K (Nat.succ (Nat.div (Nat.sub g p) (Nat.sub p r))) else 0)
  | _, _, _, K => K

def fit (k : ℕ) : List ℕ → List ℕ → List ℕ → Bool
  | [], [], [] => true
  | p :: ps, r :: rs, g :: gs => Nat.ble p g && Nat.ble (Nat.mul k p) (Nat.add g (Nat.mul (Nat.pred k) r)) && fit k ps rs gs
  | _, _, _ => false

def nxt (k : ℕ) : List ℕ → List ℕ → List ℕ → List ℕ
  | p :: ps, r :: rs, g :: gs => Nat.sub (Nat.add g (Nat.mul k r)) (Nat.mul k p) :: nxt k ps rs gs
  | _, _, _ => []

def totN (k : ℕ) (p r g : List ℕ) (log : Log) : ℕ :=
  logSum (fun v => tot k (getN p v) (getN r v) (getN g v)) log

def big : ℕ := 10 ^ 60

/-- Use the rule `R` as often as it fits. -/
def use (R : Rule) (A O : Run) (st : ℕ) (log : Log) (gs : List ℕ) (k : ℕ) : Option Res :=
  bif Nat.ble 1 k && Nat.ble (Nat.succ k) big && fit k R.p R.r gs then
    match mat (getN gs) R.A A, mat (getN gs) R.O O with
    | some X, some Y =>
      deep (norm ((R.A.conc (getN (nxt k R.p R.r gs))).plug X)) fun A' =>
      deep (norm ((R.O.conc (getN (nxt k R.p R.r gs))).plug Y)) fun O' =>
      some (.run R.d R.q A' O' (Nat.add st (Nat.add (Nat.mul k R.st) (totN k R.p R.r gs R.log))) log)
    | _, _ => none
  else none

/-- quick test on the first words -/
def topw : Run → Run → Bool
  | .cons w _ _ _, .cons w' _ _ _ => Nat.beq w w'
  | .blank, .blank => true
  | .rest, _ => true
  | _, _ => false

def tryR (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log) : List Rule → Option Res
  | [] => none
  | R :: Rs =>
    bif Nat.beq R.q.val q.val && (R.d == d) && (topw R.A A && topw R.O O) then
      match use R A O st log (0 :: gath R.A A (gath R.O O [])) (kOf R.p R.r (0 :: gath R.A A (gath R.O O [])) big) with
      | some r => some r
      | none => tryR d q A O st log Rs
    else tryR d q A O st log Rs

/-- One round: a rule if one fits, else a macro step. -/
def round (T b F : ℕ) (Rs : List Rule) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log) : Res :=
  match tryR d q A O st log Rs with
  | some r => r
  | none => mstep T b F d q A O st log

def loop (T b F : ℕ) (Rs : List Rule) (f : ℕ) : Bool → Fin 5 → Run → Run → ℕ → Log → Res :=
  Nat.rec (fun d q A O st log => .run d q A O st log)
    (fun _ ih d q A O st log =>
      match round T b F Rs d q A O st log with
      | .run d q A O st log => frb d fun d => frq q fun q => frr A fun A => frr O fun O => frc st fun st => ih d q A O st log
      | .stop q x st log => .stop q x st log
      | .bad => .bad) f

theorem loop_succ (T b F : ℕ) (Rs : List Rule) (f : ℕ) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ)
    (log : Log) : loop T b F Rs (f + 1) d q A O st log = match round T b F Rs d q A O st log with
      | .run d q A O st log => loop T b F Rs f d q A O st log
      | .stop q x st log => .stop q x st log
      | .bad => .bad := by
  change (match round T b F Rs d q A O st log with
      | .run d q A O st log => frb d fun d => frq q fun q => frr A fun A => frr O fun O => frc st fun st =>
          loop T b F Rs f d q A O st log
      | .stop q x st log => .stop q x st log
      | .bad => .bad) = _
  simp only [frb_eq, frq_eq, frr_eq, frc_eq]

def Rule.chk (T b F : ℕ) (Rs : List Rule) (R : Rule) : Bool :=
  Nat.beq (getN R.p 0) 0 && Nat.beq (getN R.r 0) 0 &&
  match loop T b F Rs R.fuel R.d R.q (R.A.sub (getN R.p)) (R.O.sub (getN R.p)) 0 [] with
  | .run d q A O st log => d == R.d && Nat.beq q.val R.q.val && A.eqb (R.A.sub (getN R.r)) &&
      O.eqb (R.O.sub (getN R.r)) && Nat.beq st R.st && Log.eqb log R.log
  | _ => false

def chkAll (T b F : ℕ) : List Rule → Bool
  | [] => true
  | R :: Rs => chkAll T b F Rs && R.chk T b F []

/-- All entries but `k` are present. -/
def fullBut (tb : Program 5) (k : Key 5) : Bool :=
  (List.finRange 5).all fun q => (List.finRange 2).all fun a =>
    (Nat.beq q.val k.1.val && Nat.beq a.val k.2.val) || (tb.get (q, a)).isSome

def codeOk (tb : Program 5) (T : ℕ) : Bool :=
  (List.finRange 5).all fun q => (List.finRange 2).all fun a => decide (tb.get (q, a) = look T q a)

/-- The certificate check for a table that halts late: the run meets the only missing entry after `n` steps. -/
def late (tb : Program 5) (T b F f : ℕ) (Rs : List Rule) (n : ℕ) : Bool :=
  codeOk tb T && chkAll T b F Rs && match loop T b F Rs f false 0 .blank .blank 0 [] with
    | .stop q x st _ => Nat.beq st n && fullBut tb (q, x)
    | _ => false

section Sound

variable {tb : Program 5} {T : ℕ}

theorem codeOk_ok (h : codeOk tb T = true) : Code tb T := fun q x =>
  of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h q (by simp)) x (by simp))

theorem fit_ok {k : ℕ} : ∀ {p r g : List ℕ}, fit k p r g = true → ∀ v,
    (getN p v ≤ getN g v ∧ k * getN p v ≤ getN g v + (k - 1) * getN r v) ∧
    getN (nxt k p r g) v = getN g v + k * getN r v - k * getN p v := by
  intro p
  induction p with
  | nil =>
    intro r g h v
    cases r <;> cases g <;> simp_all [fit, getN, nxt]
  | cons x p ih =>
    intro r g h v
    cases r with
    | nil => simp [fit] at h
    | cons y r =>
      cases g with
      | nil => simp [fit] at h
      | cons u g =>
        simp only [fit, Bool.and_eq_true, Nat.ble_eq, Nat.mul_eq, Nat.add_eq, Nat.pred_eq_sub_one] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        cases v with
        | zero => exact ⟨⟨h1, h2⟩, rfl⟩
        | succ v => exact ih h3 v

theorem use_ok {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) {R : Rule} (hR : R.Valid tb b) {A O : Run} {st : ℕ}
    {log : Log} {gs : List ℕ} {k : ℕ} {res : Res} (h0 : getN gs 0 = 0) (h : use R A O st log gs k = some res) :
    res.Ok tb b z E (dcOf b z E R.d R.q A O) st log := by
  unfold use at h
  cases hc : (Nat.ble 1 k && Nat.ble (Nat.succ k) big && fit k R.p R.r gs)
  · rw [hc] at h; cases h
  · rw [hc, cond_true] at h
    simp only [Bool.and_eq_true] at hc
    have hf := fit_ok hc.2
    cases hX : mat (getN gs) R.A A with
    | none => rw [hX] at h; cases h
    | some X =>
      cases hY : mat (getN gs) R.O O with
      | none => rw [hX, hY] at h; cases h
      | some Y =>
        rw [hX, hY] at h
        simp only [deep_eq, Option.some.injEq] at h
        subst h
        let E' : Bool → HT := fun d => if d = R.d then X.dec b z (E R.d) else Y.dec b z (E !R.d)
        have it := Rule.iter hR z hz E' k (getN gs) h0 (fun v => Or.inr (hf v).1)
        have hfun : (fun v => getN gs v + k * getN R.r v - k * getN R.p v) = getN (nxt k R.p R.r gs) :=
          funext fun v => (hf v).2.symm
        rw [hfun] at it
        have e1 : E' R.d = X.dec b z (E R.d) := by simp [E']
        have e2 : E' (!R.d) = Y.dec b z (E !R.d) := by simp [E']
        unfold dcOf at it
        rw [e1, e2, ← mat_dec hz hX, ← mat_dec hz hY, ← plug_dec, ← plug_dec] at it
        refine ⟨k * R.st + logSum (fun v => tot k (getN R.p v) (getN R.r v) (getN gs v)) R.log,
          by simp only [Nat.add_eq, Nat.mul_eq, totN]; omega, ?_⟩
        unfold dcOf
        rw [dec_norm hz, dec_norm hz]
        exact it

theorem tryR_ok {b : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) {d : Bool} {q : Fin 5} {A O : Run} {st : ℕ}
    {log : Log} : ∀ {Rs : List Rule}, (∀ R ∈ Rs, R.Valid tb b) → ∀ {res : Res}, tryR d q A O st log Rs = some res →
    res.Ok tb b z E (dcOf b z E d q A O) st log := by
  intro Rs
  induction Rs with
  | nil => intro _ res h; cases h
  | cons R Rs ih =>
    intro hR res h
    have ih := @ih (fun R' h' => hR R' (List.mem_cons_of_mem _ h')) res
    unfold tryR at h
    cases hc : (Nat.beq R.q.val q.val && (R.d == d) && (topw R.A A && topw R.O O))
    · rw [hc] at h
      exact ih h
    · rw [hc, cond_true] at h
      simp only [Bool.and_eq_true, beq_iff_eq, beq_iff] at hc
      obtain ⟨⟨hq, rfl⟩, _⟩ := hc
      obtain rfl := Fin.ext hq
      split at h
      · rename_i r hu
        obtain rfl := Option.some.inj h
        exact use_ok hz E (hR R (by simp)) rfl hu
      · exact ih h

theorem round_ok (hT : Code tb T) {b F : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) {Rs : List Rule} (hR : ∀ R ∈ Rs, R.Valid tb b)
    (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log) :
    (round T b F Rs d q A O st log).Ok tb b z E (dcOf b z E d q A O) st log := by
  unfold round
  cases h : tryR d q A O st log Rs with
  | none => exact mstep_ok hT hz E d q A O st log
  | some r => exact tryR_ok hz E hR h

theorem loop_ok (hT : Code tb T) {b F : ℕ} {z : ℕ → ℕ} (hz : z 0 = 0) (E : Bool → HT) {Rs : List Rule} (hR : ∀ R ∈ Rs, R.Valid tb b) :
    ∀ (f : ℕ) (d : Bool) (q : Fin 5) (A O : Run) (st : ℕ) (log : Log),
    (loop T b F Rs f d q A O st log).Ok tb b z E (dcOf b z E d q A O) st log := by
  intro f
  induction f with
  | zero => intro d q A O st log; exact ⟨0, rfl, Go.refl _⟩
  | succ f ih =>
    intro d q A O st log
    have h1 := round_ok hT (F := F) hz E hR d q A O st log
    rw [loop_succ]
    cases h : round T b F Rs d q A O st log with
    | bad => trivial
    | stop q x st' log' => rw [h] at h1; exact h1
    | run d' q' A' O' st' log' =>
      rw [h] at h1
      dsimp only
      obtain ⟨n, e, hn⟩ := h1
      have h2 := ih d' q' A' O' st' log'
      cases h3 : loop T b F Rs f d' q' A' O' st' log' with
      | bad => trivial
      | stop q x st'' log'' =>
        rw [h3] at h2
        obtain ⟨m, c, e', hm, hr⟩ := h2
        exact ⟨n + m, c, by omega, hn.trans hm, hr⟩
      | run _ _ _ _ _ _ =>
        rw [h3] at h2
        obtain ⟨m, e', hm⟩ := h2
        exact ⟨n + m, by omega, hn.trans hm⟩

theorem chk_ok (hT : Code tb T) {b F : ℕ} {Rs : List Rule} (hR : ∀ R ∈ Rs, R.Valid tb b) {R : Rule} (h : R.chk T b F Rs = true) :
    R.Valid tb b := by
  unfold Rule.chk at h
  simp only [Bool.and_eq_true, beq_iff] at h
  obtain ⟨⟨hp, hr⟩, h⟩ := h
  refine ⟨hp, hr, fun z hz E => ?_⟩
  have hl := loop_ok hT (F := F) hz E hR R.fuel R.d R.q (R.A.sub (getN R.p)) (R.O.sub (getN R.p)) 0 []
  split at h
  · rename_i d q A O st log hh
    rw [hh] at hl
    simp only [Bool.and_eq_true, beq_iff_eq, beq_iff] at h
    obtain ⟨⟨⟨⟨⟨rfl, hq⟩, hA⟩, hO⟩, hst⟩, hlog⟩ := h
    obtain rfl := Fin.ext hq
    obtain ⟨n, e, hn⟩ := hl
    rw [Run.eqb_eq hA, Run.eqb_eq hO] at hn
    rw [← hst, ← Log.eqb_eq hlog, show st + logSum z log = n by simpa [logSum] using e]
    exact hn
  · cases h

theorem chkAll_ok (hT : Code tb T) {b F : ℕ} : ∀ {Rs : List Rule}, chkAll T b F Rs = true → ∀ R ∈ Rs, R.Valid tb b := by
  intro Rs
  induction Rs with
  | nil => intro _ R h; cases h
  | cons R Rs ih =>
    intro h R' h'
    simp only [chkAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact chk_ok hT (fun _ h => by cases h) h.2
    · exact ih h.1 R' h'

theorem full_reg {M : MachineOf 5} (hM : Matches M tb) {k : Key 5} (hf : fullBut tb k = true) {m : Move 5}
    (h : ongoing M k = some m) : RegCert M := by
  refine regCert_of_tab (matches_add hM h) (tabReg_full ?_)
  rw [Finset.card_eq_zero, holes, Finset.filter_eq_empty_iff]
  rintro ⟨q, a⟩ _ hn
  rw [Program.get] at hn
  split at hn
  · cases hn
  · rename_i hk
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hf q (by simp)) a (by simp)
    rw [Bool.or_eq_true, Bool.and_eq_true, beq_iff, beq_iff] at h1
    rcases h1 with h1 | h1
    · exact hk (Prod.ext (Fin.ext h1.1) (Fin.ext h1.2))
    · rw [hn] at h1; cases h1

end Sound

/-- half tape with blank end, or with unknown end -/
def rn : List (ℕ × ℕ × ℕ) → Run
  | [] => .blank
  | (w, c, v) :: l => .cons w c v (rn l)

def rr : List (ℕ × ℕ × ℕ) → Run
  | [] => .rest
  | (w, c, v) :: l => .cons w c v (rr l)

end BB5.Late

/-! From the run to the slice hypothesis of the reduction, the last four steps included. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

/-- No blank entry of the table writes a blank and goes to the start state. -/
def noBack (tb : Program 5) : Bool := (List.finRange 5).all fun q =>
  match tb.get (q, 0) with
  | none => true
  | some m => !(Nat.beq m.state.val 0 && Nat.beq m.write.val 0)

variable {tb : Program 5} {T : ℕ}

theorem dead (M : MachineOf 5) (c : DC) (h : ongoing M (c.q, c.a.head) = none) (j : ℕ) (q : Fin 5) (T : Tape Symbol) :
    M.multiStep c.view (j + 1) ≠ some ⟨some q, T⟩ := by
  have hv : ∃ T : Tape Symbol, c.view = ⟨some c.q, T⟩ ∧ T.head = c.a.head := by
    unfold DC.view
    split <;> exact ⟨_, rfl, rfl⟩
  obtain ⟨U, hU, hh⟩ := hv
  rw [← hh] at h
  rw [hU, multi_succ_front]
  unfold ongoing at h
  dsimp only at h
  have none_stays : ∀ (j : ℕ) (V : Tape Symbol), M.multiStep ⟨none, V⟩ j ≠ some ⟨some q, T⟩ := by
    intro j V
    cases j with
    | zero => simp
    | succ j => rw [multi_succ_front]; simp [Machine.step]
  cases hc : M c.q U.head with
  | none => simp [Machine.step, hc]
  | some pair =>
    obtain ⟨p, b, d⟩ := pair
    cases p with
    | none => simpa [Machine.step, hc] using none_stays j _
    | some p => cases d <;> simp_all

/-- `late_exact` with the exact moment of the stop. -/
theorem late_dead {b F f n : ℕ} {Rs : List Rule} (h : late tb T b F f Rs n = true) :
    ∃ k : Key 5, tb.get k = none ∧ fullBut tb k = true ∧ ∀ M : MachineOf 5, Matches M tb →
      (ongoing M k = none ∧ ∀ j > n, ∀ q T, M.multiStep (Machine.init []) j ≠ some ⟨some q, T⟩) ∨ RegCert M := by
  unfold late at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hR⟩, h⟩ := h
  have hc := codeOk_ok hc
  have hl := loop_ok hc (F := F) (z := fun _ => 0) rfl (fun _ => ListBlank.mk []) (chkAll_ok hc hR) f false 0 .blank .blank 0 []
  split at h
  · rename_i q x st log hh
    rw [hh] at hl
    rw [Bool.and_eq_true, beq_iff] at h
    obtain ⟨rfl, hf⟩ := h
    obtain ⟨n, c, e, hn, rfl, rfl, hnone⟩ := hl
    have hst : st = n := by
      have : ∀ l : Log, logSum (fun _ => 0) l = 0 := fun l => logSum_zero _ (fun _ => rfl) l
      simpa [this] using e
    subst hst
    refine ⟨_, hnone, hf, fun M hM => ?_⟩
    cases ho : ongoing M (c.q, c.a.head) with
    | none =>
      refine Or.inl ⟨rfl, fun j hj q T => ?_⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hj
      have hi : Machine.init ([] : List Symbol) = (dcOf b (fun _ => 0) (fun _ => ListBlank.mk []) false 0 .blank .blank).view :=
        (view_start 5).symm.trans rfl
      rw [hi, show st + i + 1 = st + (i + 1) by omega, multi_add, hn M hM, Option.bind_some]
      exact dead M c ho i q T
    | some m => exact Or.inr (full_reg hM hf ho)
  · cases h

/-- The run of the table stops after `n` steps at its only missing entry. -/
def Dead (tb : Program 5) (n : ℕ) : Prop := ∃ k : Key 5, tb.get k = none ∧ fullBut tb k = true ∧ ∀ M : MachineOf 5, Matches M tb →
  (ongoing M k = none ∧ ∀ j > n, ∀ q T, M.multiStep (Machine.init []) j ≠ some ⟨some q, T⟩) ∨ RegCert M

/-- A table whose run stops after `n` steps satisfies the slice hypothesis. The last four steps only matter when
`n ≥ 47176866`, and then no blank entry may lead back to the start state. -/
theorem dead_alive {n : ℕ} (h : Dead tb n)
    (hn : (Nat.ble (n + 1) 47176866 || (Nat.ble n 47176869 && noBack tb)) = true) :
    ∀ M : MachineOf 5, Matches M tb → Alive M → RegCert M := by
  intro M hM ha
  obtain ⟨k, _, hf, hk⟩ := h
  rcases hk M hM with ⟨ho, hd⟩ | h
  swap; · exact h
  exfalso
  rw [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at hn
  rcases ha with ⟨q, T, h1⟩ | ⟨⟨q, T, h1⟩, q', d, h2⟩
  · exact hd _ (by omega) q T h1
  · rcases hn with hn | ⟨hn, hb⟩
    · exact hd _ (by omega) q T h1
    · have h3 := List.all_eq_true.mp (List.all_eq_true.mp hf q' (by simp)) 0 (by simp)
      have h4 := List.all_eq_true.mp hb q' (by simp)
      have hon : ∃ m : Move 5, ongoing M (q', 0) = some m ∧ m.state = 0 ∧ m.write = 0 := by
        cases d
        · exact ⟨⟨0, 0, true⟩, by simp [ongoing, h2], rfl, rfl⟩
        · exact ⟨⟨0, 0, false⟩, by simp [ongoing, h2], rfl, rfl⟩
      obtain ⟨m, hm, hs, hw⟩ := hon
      cases ht : tb.get (q', 0) with
      | none =>
        rw [ht, Bool.or_eq_true, Bool.and_eq_true, beq_iff, beq_iff] at h3
        rcases h3 with h3 | h3
        · have : k = (q', 0) := (Prod.ext (Fin.ext h3.1) (Fin.ext h3.2)).symm
          rw [this, hm] at ho
          cases ho
        · cases h3
      | some m' =>
        rw [hM _ _ ht] at hm
        obtain rfl := Option.some.inj hm
        rw [ht] at h4
        simp [hs, hw] at h4

end BB5.Late

/-! Long runs cut at checkpoints, so that the kernel can free its memory in between. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

/-- state at a checkpoint: direction, state, both half tapes, steps so far -/
structure CP where
  d : Bool
  q : Fin 5
  A : Run
  O : Run
  st : ℕ

def last (tb : Program 5) (T b F f : ℕ) (Rs : List Rule) (S : CP) (n : ℕ) : Bool :=
  match loop T b F Rs f S.d S.q S.A S.O S.st [] with
  | .stop q x st _ => Nat.beq st n && fullBut tb (q, x)
  | _ => false

variable {tb : Program 5} {T : ℕ}

end BB5.Late

/-! The late halters of a slice: code, block length, rounds, rules, steps. -/

namespace BB5.Final
open Turing Turing.BusyBeaver BeaverBound BB5.Late

abbrev LateP := ℕ × ℕ × ℕ × List Rule × ℕ

/-- One late halter: the accelerated run ends after `n` steps, early enough for the survival hypothesis. -/
def lateK : LateP → Bool
  | (c, b, f, Rs, n) => late (tabC c) c b 1000 f Rs n && (Nat.ble (n + 1) 47176866 || (Nat.ble n 47176869 && noBack (tabC c)))

theorem lateK_ok {p : LateP} (h : lateK p = true) : ∀ P : MachineOf 5, FitsC p.1 P → Alive P → RegCert P := by
  obtain ⟨c, b, f, Rs, n⟩ := p
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  exact fun P hf ha => dead_alive (late_dead h1) h2 P (matches_tabC hf) ha

/-- Entry `i` of the list, if there is one. -/
def lateI (L : List LateP) (i : ℕ) : Bool := match L.drop i with
  | [] => true
  | p :: _ => lateK p

theorem late_all {L : List LateP} {N : ℕ} (h : ∀ i < N, lateI L i = true) (hn : Nat.ble L.length N = true) :
    ∀ p ∈ L, ∀ P : MachineOf 5, FitsC p.1 P → Alive P → RegCert P := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have h1 := h i (lt_of_lt_of_le hi (Nat.le_of_ble_eq_true hn))
  unfold lateI at h1
  rw [List.drop_eq_getElem_cons hi] at h1
  exact lateK_ok h1

end BB5.Final
/-! Data of this slice. -/

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

/-- Periods that are tried in the lane passes with 1,023, 4,095 and 8,191 steps. -/
def dsD : List ℕ := [102, 46, 96, 50, 54, 60, 58, 84, 52, 72, 44, 62, 76, 55, 43, 106, 39, 80, 41, 74, 35, 45, 33, 61, 57, 98, 59, 94, 56, 64, 68, 65, 63, 67, 66, 79, 70, 73, 71, 48, 69, 75, 37, 78, 83, 77, 81, 86, 90, 82, 95, 88, 99, 31, 53, 92, 89, 113, 93, 87, 108, 100, 115, 91, 104, 97, 103, 111, 101, 47, 105, 107, 126, 118, 85, 147, 134, 122, 51, 153]
def dsE : List ℕ := [148, 100, 132, 152, 136, 140, 128, 94, 102, 110, 126, 130, 172, 164, 216, 234, 180, 118, 182, 248, 127, 156, 112, 125, 80, 318, 176, 348, 202, 92, 96, 369, 158, 141, 286, 134, 300, 122, 104, 114, 218, 267, 453, 105, 194, 186, 221, 238, 81, 149, 242, 426, 249, 170, 278, 168, 284, 98, 321, 135, 198, 350, 161, 552, 178, 177, 200, 334, 153, 227, 232, 240, 313, 346, 260, 310, 199, 75, 229, 187]
def dsF : List ℕ := [411, 146, 308, 283, 266, 318, 218, 326, 212, 217, 337, 320, 216, 184, 176, 145, 138, 458, 209, 136, 513, 170, 95, 248, 472, 188, 1281, 134, 1155, 264, 221, 386, 120, 281, 328, 474, 144, 230, 225, 728]
/-- The pairs of small automata that are used here. -/
def prU : List ℕ := [0, 1, 2, 3, 4, 5, 6, 10, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25, 29, 30, 31, 32, 35, 36, 38, 39, 40]
/-- Automata for the rare tables: four bits per digit; the first digit is 1, or 2 for the mirror image. -/
def libF : Array ℕ := #[0x12040302010, 0x24242103210, 0x14412443210, 0x24412443210, 0x24444143210, 0x14444143210, 0x14410443210, 0x11224223210, 0x14242103210, 0x10242223210, 0x11242223210, 0x13333432010, 0x21242223210, 0x13242223210, 0x14414143210, 0x21014223210, 0x23333143210, 0x11040302010, 0x24414143210, 0x23242223210, 0x21333343210, 0x11042223210, 0x21333433210, 0x13214223210, 0x14442143210, 0x24430443210, 0x23333431210, 0x13240103210, 0x12204223210, 0x14444043210, 0x14422343210, 0x21042223210, 0x12240223210, 0x21014143210, 0x14444103210, 0x14404443210, 0x24444431210, 0x23234103210, 0x21224223210, 0x14444133210, 0x14441443210, 0x24444113210, 0x11234223210, 0x14212403210, 0x22214223210, 0x24414443210, 0x14444323210, 0x14320432010, 0x14414332210, 0x24442143210, 0x21242103210, 0x13333431210, 0x11010432010, 0x23232403210, 0x12042223210, 0x24410443210, 0x21033433210, 0x24444133210, 0x22233431210, 0x20242223210, 0x14432443210, 0x10010432010, 0x12214223210, 0x24444432010, 0x21133143210, 0x12233431210, 0x24432143210, 0x11024223210, 0x21034103210, 0x10224223210, 0x22333143210, 0x11032143210, 0x11244223210, 0x14434143210, 0x14412431210, 0x12024223210, 0x21333143210, 0x14414443210, 0x10040103210, 0x14444131210, 0x11040223210, 0x14242223210, 0x14424432010, 0x23434143210, 0x14444403210, 0x22233432210, 0x14444132210, 0x24444132210, 0x11333432210, 0x12240403210, 0x14444431210, 0x14411143210, 0x21333432210, 0x12333430210, 0x22234223210, 0x11034103210, 0x24434143210, 0x14430443210, 0x24444043210, 0x1324444543210, 0x2133533433210, 0x2555554133210, 0x1125242223210, 0x1555255143210, 0x1344442543210, 0x14444303210, 0x24040223210, 0x22142223210, 0x12142223210, 0x2125242223210, 0x2221542223210, 0x1144445443210, 0x2324444543210, 0x2444415443210, 0x1144444543210, 0x2124454443210, 0x1224454543210, 0x2551555543210, 0x2444454143210, 0x10042223210, 0x1325242223210, 0x1405240223210, 0x1335333431210, 0x1344454143210, 0x2144445443210, 0x2344445343210, 0x2331333543210, 0x24412431210, 0x24444303210, 0x2333533143210, 0x1144454443210, 0x1124252403210, 0x1444452143210, 0x2122254223210, 0x1444435143210, 0x1404444543210, 0x1525232403210, 0x2144445343210, 0x24411143210, 0x14042223210, 0x2444414543210, 0x20010432010, 0x11141223210, 0x2144444543210, 0x1022254223210, 0x1552552343210, 0x1444415443210, 0x1221542223210, 0x1305040302010, 0x1551555543210, 0x2122524223210, 0x2104415443210, 0x1122254223210, 0x1044454443210, 0x2325242223210, 0x1555514143210, 0x2555255143210, 0x1241254223210, 0x1104435243210, 0x11044103210, 0x24212403210, 0x1324432543210, 0x1555314332010, 0x2444432543210, 0x2444435143210, 0x2555554103210, 0x2345333143210, 0x2344442543210, 0x2324454443210, 0x1444414543210, 0x1424455143210, 0x1555505543210, 0x2321254223210, 0x1545254103210, 0x1225444443210, 0x2144454443210, 0x1541054103210, 0x14414431210, 0x14404043210, 0x12242103210, 0x1555554133210, 0x2331533343210, 0x2344455143210, 0x2334533433210, 0x2225333431210, 0x2543254123210, 0x2324415443210, 0x1553552403210, 0x1523252403210, 0x2124454123210, 0x1555545143210, 0x24414431210, 0x14404343210, 0x14444013210, 0x2331533433210, 0x2555514143210, 0x1104444543210, 0x2555555403210, 0x2444445143210, 0x1220254223210, 0x2135333433210, 0x2124252403210, 0x1444435443210, 0x2554355431210, 0x1444432543210, 0x1344455143210, 0x2222514223210, 0x1335333432010, 0x2324414543210, 0x2504454143210, 0x1325042103210, 0x1142542223210, 0x2222333543210, 0x1444454132110, 0x2135533432210, 0x1220542223210, 0x2321054103210, 0x2505042223210, 0x1425242223210, 0x1324454443210, 0x2143533433210, 0x2555532543210, 0x2225214223210, 0x1434415431210, 0x1555510343210, 0x2553522443210, 0x1525242223210, 0x1433533431210, 0x1524252403210, 0x1115244223210, 0x2321035543210, 0x14133432010, 0x22333430210, 0x14444302010, 0x24424143210, 0x2433533431210, 0x1225042223210, 0x1104415443210, 0x2104444543210, 0x1553544143210, 0x2101542223210, 0x1225240223210, 0x1555532143210, 0x2225240223210, 0x2414444543210, 0x1344422543210, 0x2551055143210, 0x2545014223210, 0x1545224223210, 0x1425212403210, 0x2144454543210, 0x2105254223210, 0x25466376666543210, 0x2322254223210, 0x1325042223210, 0x1553255443210, 0x2524452443210, 0x2044454443210, 0x2434415431210, 0x2121254223210, 0x2321533143210, 0x1444450443210, 0x1225214223210, 0x1221054223210, 0x1121254223210, 0x1555555043210, 0x1555520432010, 0x2525232403210, 0x2425214223210, 0x2104435443210, 0x1504454143210, 0x1005010432010, 0x2124444543210, 0x1123542223210, 0x1325333431210, 0x1404540132010, 0x1144414543210, 0x1505040103210, 0x1554255433210, 0x2404540132010, 0x2424435443210, 0x2434540431210, 0x1025242223210, 0x2435240132210, 0x1554554323210, 0x1125244223210, 0x2244414543210, 0x2105333431210, 0x1555155043210, 0x110444465443210, 0x14414764444543210, 0x14444302210, 0x21333431210, 0x14414432010, 0x22124223210, 0x14412143210, 0x23242123210, 0x132226254223210, 0x16666326676543210, 0x210444465443210, 0x24414764444543210, 0x16666176666543210, 0x22222721654223210, 0x110622254223210, 0x12221726254223210, 0x102625242223210, 0x26466367665143210, 0x132444460543210, 0x14666726646543210, 0x21447444465443210, 0x23266667666543210, 0x134644454143210, 0x143635333431210, 0x232226254223210, 0x232444460543210, 0x23337163533433210, 0x11447444465443210, 0x166266610543210, 0x21333376333543210, 0x14474344462543210, 0x1424415143210, 0x1044445443210, 0x1122524223210, 0x2541054103210, 0x1555554103210, 0x2022254223210, 0x1224432543210, 0x1553555403210, 0x2101533433210, 0x1124444543210, 0x1555554131210, 0x1555151413210, 0x1555510413210, 0x2332454232210, 0x1550540103210, 0x1154315432010, 0x142625042223210, 0x122165224223210, 0x144556524243210, 0x122625240223210, 0x13266667666543210, 0x21337336333543210, 0x266661654543210, 0x234444465143210, 0x244164445443210, 0x144164445443210, 0x242621542223210, 0x122621254223210, 0x21337365333343210, 0x266665555143210, 0x214144456543210, 0x210622254223210, 0x14454744436543210, 0x15466176666543210, 0x24474344462543210, 0x132625242223210, 0x112265242223210, 0x112644454431210, 0x213464445443210, 0x21042103210, 0x24412432010, 0x24441443210, 0x21333243210, 0x24040302010, 0x11324232010, 0x23242301210, 0x13133431210, 0x24240103210, 0x23133432210, 0x13034302010, 0x14010432010, 0x24142103210, 0x12324223210, 0x154226254223210, 0x110104465443210, 0x166365066543210, 0x154326254223210, 0x112265224223210, 0x112226254223210, 0x24454744436543210, 0x222321654223210, 0x23557553556543210, 0x222126254223210, 0x26666176666543210, 0x234644454432210, 0x166661654543210, 0x132555565543210, 0x155551265543210, 0x135555265143210, 0x266166645143210, 0x124625024223210, 0x142556532403210, 0x24417464415443210, 0x162126052543210, 0x110621054103210, 0x222165242223210, 0x17272623252403210, 0x24474644414543210, 0x2133533343210, 0x1524452443210, 0x1344445343210, 0x1444445143210, 0x1124454443210, 0x1444445043210, 0x2143533143210, 0x1142514223210, 0x1555532543210, 0x2404533433210, 0x1335333430210, 0x1551232543210, 0x1505042223210, 0x1001054302010, 0x1204420543210, 0x2341035343210, 0x2333533431210, 0x1224451543210, 0x1553450343210, 0x2321014543210, 0x1424424543210, 0x2554215433210, 0x2325124223210, 0x1525242301210, 0x1555225143210, 0x1143535143210, 0x1551554132210, 0x2541054223210, 0x2125333430210, 0x1555511403210, 0x1405210403210, 0x1121544223210, 0x2223542223210, 0x2432510432210, 0x266323266543210, 0x155556255403210, 0x112226542223210, 0x212226542223210, 0x114564444543210, 0x140444465443210, 0x232604460543210, 0x132604460543210, 0x210555516543210, 0x154364454543210, 0x266636615543210, 0x234644454143210, 0x142625242223210, 0x114624454143210, 0x142625224223210, 0x155556565403210, 0x142644454143210, 0x152556255403210, 0x153564444543210, 0x14474644414543210, 0x162126252403210, 0x252551642543210, 0x150364454343210, 0x12212762254223210, 0x242625234322210, 0x114464414543210, 0x232625242223210, 0x254621054223210, 0x152526252403210, 0x132556655543210, 0x222142654223210, 0x133635033432010, 0x232265224223210, 0x222165224223210, 0x150624454443210, 0x122226054223210, 0x145624445443210, 0x166636615543210, 0x232161533343210, 0x111644454443210, 0x155556510432010, 0x252526252403210, 0x155556565423210, 0x112124465431210, 0x122326254223210, 0x214624454143210, 0x255556565403210, 0x266266665143210, 0x234324456543210, 0x152635233430210, 0x21666667666543210, 0x11555555765543210, 0x144623254223210, 0x166366252143210, 0x110265224223210, 0x156265242223210, 0x243556655431210, 0x150565044302010, 0x154621032543210, 0x155556515431210, 0x214256524243210, 0x154144446543210, 0x166006254143210, 0x166426645423210, 0x155553645431210, 0x266635334123210, 0x24353373633543210, 0x21333373633543210, 0x15554555676543210, 0x22212762254223210, 0x120556565432010, 0x144526254223210, 0x130605040302010, 0x23333432010, 0x22241223210, 0x24424343210, 0x24414343210, 0x14444232010, 0x11333432010, 0x24414332210, 0x22333433210, 0x24414432110, 0x24430143210, 0x11223431210, 0x23234223210, 0x24410413210, 0x14414231210, 0x24140223210, 0x14434423210, 0x14222403210, 0x21033432110, 0x14040403210, 0x11030143210, 0x14141312010, 0x14040302210, 0x165b244a94487444465443210, 0x277547b7777773a9876543210, 0x2555a551958555576543210, 0x1777a777777978765143210, 0x17644b2a45498444476543210, 0x232b6666a6666987666543210, 0x2565455ba5559558756543210, 0x13222ba948222762254223210, 0x266196666686676543210, 0x165924487444465443210, 0x14446b4a49284744446543210, 0x244544b443a94484476543210, 0x244194487444465443210, 0x144441ba94487444465443210, 0x14476b444a294844476543210, 0x244949814444476543210, 0x2224432543210, 0x1044444543210, 0x1123514223210, 0x1444404543210, 0x1444454043210, 0x1133533431210, 0x1550555543210, 0x1144424543210, 0x2555515431210, 0x2553555403210, 0x2551055343210, 0x2552255432210, 0x2324432543210, 0x1554355431210, 0x1553522443210, 0x1331533431210, 0x1444454432010, 0x2444454431210, 0x1555555431210, 0x2224454543210, 0x2145214223210, 0x1553515431210, 0x1324454131210, 0x1555110432010, 0x1535240223210, 0x1551554213210, 0x1425212423210, 0x1552524323210, 0x2344454132010, 0x1121524223210, 0x1424454432210, 0x2121254131210, 0x1543054103210, 0x2101524232010, 0x2114454143210, 0x1544454231210, 0x1131254223210, 0x1553532543210, 0x1125042223210, 0x1345224223210, 0x2555255432110, 0x1555242303210, 0x1224524223210, 0x2334425432010, 0x2423533433210, 0x2343435343210, 0x2551515143210, 0x2231542223210, 0x2135243431210, 0x2222534223210, 0x1324445043210, 0x1344424543210, 0x1404515403210, 0x1225333432210, 0x1324252403210, 0x2331533543210, 0x1525012343210, 0x1144454302210, 0x1121252403210, 0x1421252403210, 0x1244454343210, 0x1544254223210, 0x2321232543210, 0x1544440543210, 0x2125242123210, 0x1344452431210, 0x1325544403210, 0x1254542223210, 0x1335340032010, 0x2553515431210, 0x2434414543210, 0x1555214332210, 0x2551515543210, 0x2551535543210, 0x1104424543210, 0x1525032543210, 0x1551055430210, 0x1443254223210, 0x2135533433210, 0x1244450543210, 0x1541254223210, 0x1101010543210, 0x1124454103210, 0x1121254131210, 0x1202354432010, 0x1555324432010, 0x2513254223210, 0x1334524223210, 0x166546666986676543210, 0x166196666686676543210, 0x176926666668676543210, 0x233329387336533433210, 0x18244b5a49482744465443210, 0x233333a1933387633543210, 0x244a4441984444476543210, 0x144a4441984444476543210, 0x2a96b66a95866676666543210, 0x144a5928447644445443210, 0x233193833763333543210, 0x2144874444446543210, 0x176666666928676543210, 0x233333a4987633533433210, 0x2777a777777978765143210, 0x2667666a666928676543210, 0x222122ba98222722654223210, 0x2324444a987444465443210, 0x2423484764444543210, 0x14444b44a9874444436543210, 0x144944814444476543210, 0x25555ba555559558716543210, 0x255555559551876543210, 0x244446a4987444465443210, 0x265924487444465443210, 0x166669266867666543210, 0x144b944a96872444465443210, 0x132449444874464543210, 0x1122b22a29872365224223210, 0x255595587555565143210, 0x122192822765224223210, 0x1ba49106540ba498765403210, 0x1666a326666698766543210, 0x1b2b2a2924448744462543210, 0x244544b3a9487464444543210, 0x2324444a944874465443210, 0x1555a551958555576543210, 0x266669266867666543210, 0x177387797765876543210, 0x1441484744464543210, 0x288888876a4889876543210, 0x263393938376333543210, 0x254777777391876543210, 0x2444a444498174465443210, 0x23837b3b3a938376333543210, 0x15422b2a29287226254223210, 0x214564444543210, 0x243635333431210, 0x155555265143210, 0x214464454143210, 0x222226054223210, 0x242556532403210, 0x166326615143210, 0x266166665431210, 0x166166665431210, 0x266333265143210, 0x152104465443210, 0x105553655043210, 0x115142654223210, 0x115556555143210, 0x266136654131210, 0x255561554133210, 0x240634533433210, 0x166166321543210, 0x13475644452443210, 0x254365035143210, 0x14674424446543210, 0x115555565143210, 0x113553655433210, 0x154551654103210, 0x100224462543210, 0x133554365432210, 0x23272722654223210, 0x211634533432010, 0x166666245143210, 0x166006245143210, 0x142106542103210, 0x132604444543210, 0x114564442543210, 0x153436533431210, 0x130165044403210, 0x254621032543210, 0x232556542423210, 0x110556555432010, 0x122625042223210, 0x165625542103210, 0x155553645430210, 0x114644445143210, 0x164641054303210, 0x213553655433210, 0x266146514431210, 0x102604425443210, 0x152553265403210, 0x110144436543210, 0x112261654223210, 0x114256524243210, 0x120106354302010, 0x115144465143210, 0x212464445343210, 0x134555655043210, 0x166306654103210, 0x122065224223210, 0x110605040103210, 0x166161654302010, 0x166132565432210, 0x15472622524223210, 0x242615311343210, 0x266635315431210, 0x134555610543210, 0x122323654223210, 0x102226254223210, 0x240554655430210, 0x100556515432010, 0x142604465143210, 0x234165133343210, 0x144496484724464543210, 0x2323383763333543210, 0x1546654a666329876543210, 0x12422b2a29222876524223210, 0x1444a324494874465443210, 0x1a44b4ba44494484476543210, 0x144441984744465443210, 0x177775a7779387776543210, 0x27644b2a45498444476543210, 0x12232a29822726254223210, 0x114449484744464543210, 0x172a2928227226542223210, 0x19222ba928227622254223210, 0x2888888188876543210, 0x1441484744446543210, 0x293333a9857363333543210, 0x254663a6666698766543210, 0x1821ba2229822726254223210, 0x29834b4a49874444465443210, 0x2335b3333a398763333543210, 0x166169866667666543210, 0x1328666726666543210, 0x232449844744464543210, 0x164649874644435443210, 0x154a6968666723266543210, 0x1222b7a159228761524223210, 0x244324b444a98744465443210, 0x28244b5a49482744465443210, 0x2387476b44a98764444543210, 0x144324b444a98744465443210, 0x1448414764444543210, 0x254747737898776543210, 0x2366266847666543210, 0x144445984724456543210, 0x2a7b7775777a9877716543210, 0x176968666726266543210, 0x222221982722654223210, 0x14434b2a49448744464543210, 0x277387797765876543210, 0x176a4944844764445443210, 0x1448454764454443210, 0x122122a9282726524223210, 0x222329287622254223210, 0x15222b2a29822276254223210, 0x192923282744462543210, 0x132a2229872622254223210, 0x134424a9484474446543210, 0x1547b77a77777397876543210, 0x244944494824476543210, 0x244441ba94487444465443210, 0x232333398736533433210, 0x285958252557655543210, 0x2255835557556543210, 0x16616666ba966866676543210, 0x123222a2229827654223210, 0x276a2447690844476543210, 0x146626ba69666686766543210, 0x1bb5b3bab2b9b8b7b654b3210, 0x232444498764476543210, 0x122b2a2928232726542223210, 0x2331a339833763333543210, 0x1124468744462543210, 0x277775a7779387776543210, 0x24234a49487644454443210, 0x14442a49874464444543210, 0x2443a944484744476543210, 0x232222222a9827654223210, 0x222122b2a2292827654223210, 0x254777779328776543210, 0x275555ba9a985557655543210, 0x136549866766666543210, 0x1548487644454443210, 0x1428444744464543210, 0x1444a978247624445443210, 0x1443b74a94487444465443210, 0x1648666675666543210, 0x164666b4a5666986766543210, 0x142349487644445443210, 0x2423484444476543210, 0x144b4ba968274444446543210, 0x2331b333a9387363333543210, 0x2777a767797827776543210, 0x244496484724464543210, 0x149a4994874464444543210, 0x233498375633533433210, 0x144b444a49874624444543210, 0x244194484744464543210, 0x2144b44a94487144465443210, 0x1628ba2928222726542223210, 0x172924822726542223210, 0x144898447444465443210, 0x1a7b7775777a9877716543210, 0x2794a793388763333543210, 0x13298a03298703265403210, 0x283398837633533343210, 0x166926666628766543210, 0x155a7559562558762543210, 0x144444b3a9487444465443210, 0x267669666678766543210, 0x2333ba3333918763333543210, 0x2338437346333543210, 0x2855555b55a95558765543210, 0x174a2928474444462543210, 0x2844744a494874436543210, 0x177547b7777773a9876543210, 0x13277b77777a9877776543210, 0x2227a549254827654223210, 0x1102218721654223210, 0x22222a23298765224223210, 0x244544a9444874446543210, 0x1128222726254223210, 0x122b21a922282726542223210, 0x216666a9666668766543210, 0x1328474444446543210, 0x144b454a93484444476543210, 0x144425987644444543210, 0x188888876a4889876543210, 0x2167777787776543210, 0x2848666766666543210, 0x2229828b27a98762254223210, 0x245b2a4444948744465443210, 0x194a2946872444465443210, 0x144798487464454443210, 0x1a966b6a96666827266543210, 0x132449844744464543210, 0x19666a29666668676543210, 0x233968473363333543210, 0x233331983373633543210, 0x134424984764445443210, 0x2555a955857556532543210, 0x1324444a944874465443210, 0x1844444874464543210, 0x233a3938372635333433210, 0x2743ba4948474444464543210, 0x264363b6a9866667666543210, 0x134429487464444543210, 0x275595855557556543210, 0x12242a29287625242223210, 0x145449844744465443210, 0x184449284744462543210, 0x2464544874465443210, 0x213393833736333543210, 0x1445812744456543210, 0x124329286247654223210, 0x1598888887b8a988876543210, 0x233a2933873635333433210, 0x1422222b2a292876542223210, 0x2124468744462543210, 0x2722822722654223210, 0x284a4944484444476543210, 0x222226a2982762254223210, 0x184a4944484444476543210, 0x244445984724456543210, 0x214198444744446543210, 0x1a976999999b9a98676543210, 0x2844744a987444465443210, 0x266383966383766543210, 0x233333a3987635233433210, 0x246941444874464543210, 0x1222821722654223210, 0x1443814764454443210, 0x2338337163333543210, 0x2a63b53a33933387633543210, 0x164a4494487644445443210, 0x264a4b444a984744464543210, 0x14894447b4a98444476543210, 0x263938373625333433210, 0x235525559558576543210, 0x12242b2a29872625242223210, 0x1222587265242223210, 0x194b27a944484764454443210, 0x144b44459a987644454443210, 0x1666666b4a266987666543210, 0x1b4b44a442498474465443210, 0x244194484764444543210, 0x1144448174465443210, 0x144449218764444543210, 0x1a2b2a2928272625242223210, 0x1528557556555343210, 0x2777717778776543210, 0x155525988557655543210, 0x2331383765333433210, 0x24442b4a49444874464543210, 0x14244a46298744464543210, 0x174a4928474344446543210, 0x27778a77794787736543210, 0x266796466826676543210, 0x266a4666966867666543210]
/-- How often each choice occurs (with repetitions), and the choices for the rare tables in the order of their codes. -/
def freF : List (ℕ × ℕ) := [(324, 1), (476, 1), (227, 1), (142, 1), (116, 1), (106, 1), (101, 1), (81, 1), (68, 1), (60, 1), (54, 1), (37, 2), (31, 1), (27, 1), (23, 3), (22, 1), (18, 1), (16, 1), (15, 1), (14, 1), (13, 1), (12, 1), (11, 2), (10, 4), (9, 5), (8, 5), (7, 2), (6, 1), (5, 5), (4, 13), (3, 10), (2, 21), (1, 6), (13, 1), (11, 1), (10, 2), (9, 2), (1, 4), (8, 1), (7, 2), (6, 3), (5, 4), (1, 1), (5, 2), (4, 5), (1, 2), (3, 8), (2, 1), (1, 2), (2, 1), (1, 2), (2, 16), (1, 2), (2, 9), (1, 82), (11, 1), (1, 36), (7, 1), (6, 1), (1, 6), (5, 1), (4, 4), (3, 5), (2, 6), (1, 214), (6, 1), (5, 1), (4, 2), (3, 5), (2, 7), (1, 391), (77, 1), (6, 1), (1, 1), (42, 1), (2, 1), (470, 1), (17, 1), (1, 1)]
def pickF : ℕ := 0xd9ce7204adefce578f897759d521556445643e8703bce2ad82376088089e0a2eee2a0dc19a546cc3d594d950502ccb4051a1e9c3d08ec03f62b13f03502fc8a5c78ed5f278e55da8a995e86903d3f849440cc65ca7134ffe0f1af9a919344ee903d53dc79c42e80566f56b7de3388ec50f6a8f7d600d4003f9db9ae6add2cb961948ec868423dc0cd518eb741199e2b74da717f780cbb6c37f8882bc0b851f258ca4ed980f0929c541f41f29ab6d3dd5f8bf93517f192f718b2a55adefc7de1dcb93be0263c6b48aa06f7b4c6bbd1d12c9ea4d9ec38fe5d54f4dc3bfeb3d07f3b149d6596698de61bebc1360b8bd9d7e2c7545a38109dd249941a1338d208918da6c67cf49c572acbe3de8f322e5e67c335af29abc4218350001ee1955470decd9eec6e2082fe946e4091df4003e0779236ed2c8fac37a37bca141796d5f86a27a02ea7f21ef2eeffba2a8e59f5966c6f446b2effef70f7c20ce812199d7a26cfaf30a9a03529ad263b314a4da8da99d9caac27b4ca54d385ed71f923196ef2b23fe3f325b49658b338c1acd2ab58993cd1cdfd8534d7afb04ec62c1d87fc0921817c36969c9d2b86cc4a21a7820b366b6cb10391328af56156b93570924f2f6291aabab63c129b7943ede666249d8e3893af0394b98efb2b4a3a2ca30af5ff23a7c05fffabe30c7d6944e1b9e9a6474e6d87c33097e2461fb9aa09427981ca001cc6dbf29390faa32ed7e71a56ddb23cc5fd5d27d407f00b22827e9763c64c1fa0533120a64ed2d31b555c63fa0079bd68d19247152b8ee3027dd3d8fc8973d910fd588547bf5faa36fbb83d30971b3223ed24b292260cec9a7040d7d15151c4569b2aaf4094de7898a9bf17caf9778f3b4965e241b54c2cf5fa2aa7c4d8e7c71c0e3666ec9bdf136b5d0854477e04c1ea04706973614da1be0ce70d03f530c94c5b372a309c4e82b442d00a3f38298e8802e307004741c5be2d14e7a8f6275c3cf3403d0395e4dbf5ae2fbf53ae6afa206b0672a80c3dd415034ce58a097d47eb0a8c270ed595814187a965f6c183da0533a2875eacb3546fc0818f80fe0ec7eeca9881683078cd018a0aa3f4ecd78cc34f3be1b0e6bb11e54de0757b001cb3bd931c5d3b26e32d2c857501cfdc32ef8566361c01a75e289af95ffb038564f66e0b500220d3c3f202a0ae6d10ef07214b10d7e91b876444b268033dc0ce7fb3c6496c7ef08eb0634b21ba62b272cb20c89c357b44f398d47948f979de0449cd3a949b267c6f8e9bb837fe862b50acdac449bb20d426d696f3411b2730d2975c37917be5e633c26a2478d39cf44a76aa3ff5de44960e6af3d2466d5dd1f021313daf9d4e404c35e5b8677438f4fe31bf32bd5d02ebda4fb700a11335cf3cb4541d66803c229aa8bc08e7547c3b489fedc4c09bfae1a0da768a98d21105506fa9831096ecff9a362ec49f4858a9e2b86d2284f5afd9fbbd91d59bc66d6250fac0e2fa805641971731735903c72d06b640f79261823470cfef37b4b66482101a9647674f3fc449f46a7ebe4df1b25120913dacd484730e69adbdbdb219f0bf23d4c6826477c4e05ce57c57e0296f6b053c0be091569033c02240977be6288d7c7e5075b95deb6ad2d5a4fec258e00f568debfb0aadea1f1dca1894bfad40f37ef54ad145b6d72bce301281f880ed0da6950354efe662ee114c019356e435d74cb2afbffafea7dcb1d9efc308778e9d215eca8ef4e4b3899e3f5c989f533be25b1ce6189815ce2de6ccd8171fabbdbdd9a0d96c3068aa3f0fee6112957bbd6a219333c3f2ca8feeabe4a91204c4245ab07f29c2ba81e7eff3c100b318f1951083030b0e533c9a5318d99670b157ea64260b91f37a514c9af270ee19cbf2d1f7103085223cfc16749fae024bbb1666264219b0e5b74647558012b72de933127cc08cdb22e19b4a876c533e6215741cc41ba294238476ffabb590c80cf7003a7d7950506a9b8cded688068dd7c6237fae24ed638f8ca75139d78fcade0b77bb585bf17df9594d72d75084826c2e8930fe388e1eb321d2c91bc64b599446dee176f597b0bfc357e0ceb32c677881585fe53fa5bab327d1a22007dedc98154777de9e7d04aafca6c463761ae0610d51783222c4316b1203115620ff923aa58084867ac3608d5f11322ad7ec56def306a4dd4d85c7fba6b15ffcfad2c976be35d66efaf5ab03551d96cae96792db69899cb6d9df49ce4488be3ce3bf76705476196942afc6a5ada26308e98f00eb6c5974e76b4e7f00381177246464f19cc19a1aa9757eb784a8cb03c083576b426e7285e40132230775bd2984317ea3374b74553826de53d7df9f9a9b29ae9a0d07f2fcc033e57f0dded37f4e60280a7891af8e680a148346bebbaf27cef5fa95d1292e2419abd9ee6dfded341df9e0bf2dc8477d132ca99070b295de1cd9ed7bf818483d4c30e146e870797586ac29eaf441fcaeb388d75b1041ff96a4a8b0696132dda62d881904f6af71d71b3e4ca42d237af8f43e13f009cb735c0228bfa071a8c90be5401be38d437dfd936ed4137a86bbed0cd5161f9ed3e891d9ec4724149a49de6114c54eff3e7896c62174b8b37b4bd97398419674d07b7c3f638535cf6268019963caa910520edb47c45047644edfac37de7e2007345088710ff12300f980cc97db00b2e2031c1fe72469a3a5ebec00e590d7a8d680990a172e9665fe222c27dc4beb4656b60a241ee0030c5ac50f13459bf74a8c7a4f97d754e1219df597275a8cb2fb0932716fc42900d8d2effdd948d8135a6259f0c4132a93af9fd6383e59d33c5c6f0d8fcbaaef2b871282ac08aaed233a8a0d9400e67d4cf935dbdeee09f4c1d8786d71b8a9270fc5232d065536f9c238e1357bba233c4ce78231f66e377dbf5602219427f632823f00c4e6bf3a7b27fbc1ab42081d539f46bdb316c31b580ab4a8f38816f0247686e45221a314b7ce7479b73a1cb727afe6548752923178f4bba79e1d4b4a02ddcbc3e555f8dcdd6d98bc91290d856e2aa1bed53854c9402cd268bb131ec292d4a9b9862686f9da0b86230a7d7b89d04621c527f1ba3252a8d004c32b93e95acd1a87a08d72c0f239adf98bf239625a0f5a23691c68d21ab600fc1abca1f146bb1856ea65a28cf1b760b4c164dd1fcf32d2632190cf64a30eaaa8316f1f78ea1ead9e0e12b39cd6edf7d0bc8171ebb8845f06ae207eba3560ce2fa2db72ff8a959534a95afa238e508d0709f92e865fcf3b4643a0591eee425f798768772435d94e2b7eb89d84ebb040ecd907b44bbf16668a071fd89bcee3e65dcdcce24a91e0cc32922c40cd268613b9644e6aba5cd4e127210ce56f4c7bbd718db18c7fa18e9a7b40e2f4ddd418ac833b6754469ce1b3c1a5a15c90c598f3275be5724c096b69ce628ad9c3ff93af30cfef289dd24f19eb771a6e4cb3fe194abc65d216a29dc27a587e16a4aa6934eb9bf3e20d2d9aaab59142a9df37e6c00e270e1146df770825abc873308b40936abfd00dd9263e816b6e699d14d87ff5a10d318500acef48f73955af30889e35bef97eb6503dcc70aa4c124e5ca5adb38a0ced7aa8d5ab54bdd8e9ace553aa862e2be2f01ddc1e9ef59aa32df51348f88a01bb005344b5f0d24f9537791db060e760f027e738c64b6c39c5a93fb3ba13b852b211dc28e3470826e84e5d7c55a8138baafd89d5f5ae6f7709d4921f71b9b3105b123b9531bb8d39dfe3fc4baf8a9d25e56fc7af489ef31acd54707761a78c8c22248eb69a9f2edebc2297897e933f491ab84f1c3c56127baaeb3e95320342e54393d206e87b4795bd252325d6d5ed9b2e665cdde861be32eb64e1acbbf0f069ad802860a1d019aa96a2a1238561d0c0b7f43d625a85c82950dee6ea88dff7fba9475b674ffc81bfb0ee86e7d82b8dc108ebeb3b76dfd5869029cbc8dde793a8a43e59774a940fd1e9865206fecfb750eebd2be17eee01b731150cb72a6a32f7b07c95e65c8719d0e446bc5ffe6ae64a4dfd0c5367c6f2c5f4777928879f809ef47eabc64fcdad0e096f0c2251b2ca2494eeb304aa394051e297acb8b11c6e4a8134483e1be8dc0cf5976ba28ad6c77c14c92880b56103fff0053db288d23c860faa07f957f429d6628130ac02a2acb927c8edf4eb710595cfa36eed67f70a671501f408b7c9133d2355541d737734f0e6b34a51d83ee28836333ee8db280e4ab1c1ef072e951d54963b8e227eba4783c9cbea8d66d83bd3fd87af1e707de481ce356eb03c5b3a0951d59beb75033e87fe3ccbe8e561bf8855a8f217b5f432419bf30044275143e76167ad32329484ab263cb20ef2d0cc45b5d5b5e2b080564acd1f128b690f59a83029777d819a553327d1c65c4f7fbb18b200cfda70adf9d8bfa64934b3864d16a05f1e446b4dd6553781772281b5f5b147e8a2794a08bc94d8bc74c7174cf84ee4ea3680bec7f6de7f773e459ff2f151a14e4ba183016eb8f125cd07cb013a37afeaddc963d6ee819c0341d4b91c0f20385fac2cb092ee9d0554b23c1e3746f28c84a967e1ad96466c49c8995e3d3592a5649d75da861673de82e3aaff0ea4408c7a9c023757b78ae72051730974a52e7d4d7ff7c1f61249e95c9b73e98a484dc9e05a38b1b45fda12ea2125c744fc3314159a7076385437d2c850aea0b7b4607b01de298339edf82ffb193a75d35c231d17caa26a3f7bb05e409942bc48fb489408f660adcd6360efb88f974e15bca565e9c45cc55749de53110fae27f51864f47862068ba57dd11d696124f52fe1ca1921c4687a48aafa00d0504062d58522dc435bf076aff73ba892668e07851976f366dd29a95798e73d53b0b30f23bbbe39ce063333e079bf301324f46e190d49546cbeeb1cd9bdc1d917b4dbc6081fec323f1efc9f225f369f191be86c60cb53a3b782657716c15987588730225674e1ae9098803c29f8b6ce3f1f3cdae0fc6da0a96f3ed66156e67a5c3e1e39575974b988b67840a707bab17463ac694ddd6e46b6d5ad41dfd4e156d71147f492b03b2d8536608dad3286abce1aa26bca017ea8817ac061fac502219a9cdccc20baa48f0af818c75e5ad4e914cb87042092a09a7fb01f751d19618c0bcbc6d9894944d08ee1b2657373f2815ba98d4deaabab41262253947bf56aec53be228a19d5ca852e271a74067912738759aeba83fad0223534e24426f30ea14b67c3b1d01562b921a96111e7aef6a00c289838c1b1d21eabfa25ec9195d2e4984f8793ead668338712c7c0b0230753fa048ad5313fdba6deedac2f96d4fb478fbd01746fb5bcd770faa788eb5ddc38b6cad995d79e017a334731a82392503b629bdd4799c9d4f76e99dfe53d139ff538f606738908980fdfe16b6624ead4078c41e6dbbc48bb5e72f8be40bb23f4a623ee9df8a8accd5c950ec2477936c36c9083440e138502e5de582f2e4bfbfc9725912de393749b87bb9ceaef5424ffebcc8e1ea474ac76572353d58827c1c1e8cf7e1e486679f31307fa228e1c8e0b44898355785e68e57970e73e1fb29a963023ff4339e7a1a83a9a2b8eda59165ebcbf6fe7b858ddc9ad5920f62d4e098a8cc0c411b3f72e746d8f04835d3241d92fa86a341e5f12f59f0b830ee25326be8bce8a97fa788f92776fb0a511ea4a5d21f94a432a685b24086c1aad918d7ba1ea0bf5786f65e73611ae34afd09e4c87d7dc533b8bd557440d4bfa8ade98f5cdc8525e2c05b00894135b67170526c21ed3c7f396f924f34fd10cc58c1650a7cf72d37b6440c1e7a5471dc27c2ddfcc2d97d15155d1bf38e66ec8b8ade2ec39196f9d8b532f0f142e9e520a0a40f13ae4c2c1e29b98571c3f658d85ed5842dbf4a4f5875ec284f48ac38c457073a1d516df65c44d7c426ec537f11155ed6b066b75b24642847065a29fb1c925f3b04540127e78e3c8819e9b9afb0da690cb21579127898fc06daf4d64e1893fe2faa523e3e8a02da9419a03285cceea458a083a43483e83fb106a1a88a5d23ccd0f7c364740865df6d3368d2d331ffada3d343024e3ff631928edb6f69abd4d5d5603c6d7acd089cb758a4d23b0e07aec477e8d196e52fb85c5f52c5c346e2c97939399fcb3a9497d622f37e658e386fc80917b8875a8e8ea085ba3c4730ff9cebcaf86b19c76cf694f3e33e5f6737b7d0154f97a22f23c87d93bd22691cebeabd00ee4ed928a64ec8f395d84d0112ca106dd65aebe36d1be4ab0e80b67678df1fad5092135395457abe93bf059bad98075130c56e1078e856839596e965016f5924029b1c6d3068754036ea7ea4b7aa3675858ae454a8d438fa4c2f0d1672d21548bad625c3bfc7201d7ac1612be52995abf7468c1bba884d7488869033c4d5552a513ebff510428e743a6a864343f057010bd68c2097c4addbaa54843c47b9d903b4f0295965dc1033037c88224b28ea9efc3afab94a12f6405c38f7a2bff4064894c4739ef2435aab771bb0ce8a0ebd06f7c823f245e4322fe25b97a3dfec3563957cedfda9d385835ee859aac5a21958f88bd044687f34d73d3271c0d47645a67680bbcc06cb9ef1a818a5c8e223e994bda07f17a4367082a0ad9629a718d47feff1cb8662b4b91a4a69382a4acd9ddd4d3d8af40fc25874726dd2438528d8fa7e55f4313066a39a75292fd54d9ad323cf996a8c11d48607d8f1be6586d5e3b1a8b41df47309572fc5d54da400aae69af48bd96515cf603af701fc7fb43215622d19281836621682d7010f77dea9f3cd98ef3bea6eeef4ac7e6f9d78dc1c9833ae96b2f11bad03fd6ed5c8eeb29e5c5ffc294d006859883244a46c1d17aab7cc3c0765a1117f0d844fbe8c7cdb2311b0e2069ec6a08f326da5a16aa87c37521a0268102e914a9a470ca1673f3709b9cc1707099b03cf46703b11413752d3d4317a56db2fc089e0e0e56ee4ceb8712bef76f2ba0ec2309f7b6580b39ba5930bd866471a1488b7932e8cce314340f9e6749b91516268ba56120aa24c65de0636f1360c4af3cab40a371faf309ec74d385ed55e1240f47e0126b9270907b9eeb42c6cec752d32832c2fcf52155593ecd3d8816fa51245dd92d487180d931d5afa16989e5a7ced435d18a0f88bca0d9b5570e261aa61a003c6d25a3b12ed5be7c1cfb5a605be18c389516474207a7ded7064d04be18bd36a245180258d8b1e9cb2df541848c8262b345ca0ad458b4de86820c8b5eff4178448e6fb26f33d15428b45ad04e98ac48d5537a4c1dc3811e4fc09a090b6b2f2798a9ef806402fcc53387f3ed2e7c49d38fb0505bec490d9beadb1a5c1ad5995b32f4814029bdd716842c85beeca495491604ddb502652d0abe56e9ef63138ac12fbf0191566065ecd052d0e4207f0ded49bb9232cd6d58adb6faa61a1c9508f3b3f8b55b4f8100619580a615fa4a4410972e828bad9c76c3d394c9e7935f9046cdde450f9a2d60bdadd788616edbba25880217a41505a5a0f7d529c152ee0d91954834825ea83cad50f59194cdd80877284bb886cc63daca37dee6917bbd93cd1f8155bbdce612cd120650d2cd217a520be1ab3abecfae071f7786e95b90fd40dab86809f6e0d5a60160e0b8db32d9ed0223e7a4a9a907045b3738dc8dcbfec32079c1b6e74e1fbf7fa6b6e8b7fe60fddae509834de6934d428b8210192c6651489102cd17566e9f5e833cceb798d321b038c1d3f1752675a10c9af0dcb267a463a6595e2c03fad327a956fa44836034c2a6d5c74f697984444678693379ff1648d3913d2c4a96b01597a1b3ea3f7681987a6d1a5796d73fccd19f0ff140ea3bfd8d289f64da5d81775b926578256c3ddbaa0f698a32867fab7e41ba54b11b19d91f3d02b2b24d822b76114ee9073028f2140f68e228ee1d1d9be004d92fd3383a4b5386f39ed07d9e433bfa57eeb60b6f24f3121ec71f83d73a91cdb12cb7aafc53a2c17c880a88e63baa0f40ef66c715f4a67953d7628907fb9b52829c679c59fa24608433648ddab08579edb2a472b31fbe90522a71fa2c910bfc6cec18be99c9beb10967325f1639dc79e3e7f6482bce1305d989a753b59c6ce139d16ef6d02df4148682a4429f91f8a7576a8b875d884830dc4dd6d35eb4c2aaff76d48e00fb285558457dd6ae7d4c0b604709d7668e241bf66c1dcad8556cc4122b61a7bfb9cb1e9a04091b01bf5b09bc8d7ac3eae70e3057e3a0e394d66cb4d1311dafde80492cb316dc5e3619f15c2ad7fb449dbe3e3e70ae7dbdd79075673d8bc1067c80a1dd83695b5497664501bf44bc0f003f2ee21e399c1ecac1abe6a043d0668c305979c677e01762c3072886fe1008b2aa875289afc2525fb8076bc419eb2a98a75740c6cde693bcdb762bbf354bd2b0519da1c8d9787aaaf434c2f32e14996670d4c1d7c6cdf34b1ba62459ce17f761ca0383a322791c717d18ec4ee695a7077e5322f45948c4c1e05b641811ff94b44ead8ffadf391e48f0d790f1dbe376d1c51dc97085d858be294967fd44ba95fc2400fd5d448701e92bd521dbdbffa201ddb82b871a2525aaae07ca5015d61802ff7aafdd6b1a8edd8fcac542f4f51c090cc3f4502584275b5459cc9d3215e7793a2fa0b9ee570d0e0ecfa877ae7707654c5246bf006387b33c7ce8cb93965454c2ed1ef78b7442ac77303f0b65fd6c6257ddb3140b9736da574326e4390407faa0d9abd81dbaf5a72a28b19d883c73f2c596da78ee2d30903d95daf25e816ca827652a9288622ec8ecf4e2193943459ad37377e3777e6ab4d438a1bae889f1e0f90de8ab2281d91f66d9cb0fb1d1c2f20e9ea0f14a87fcefa053e4f16903721aa4271b91283e3f638a31ef08ef717f2727cb59825f7856a175fc23afeeeb6e7647a38ad57eea0d4bf0150526326d1cdf127521e63272c48429e4d6f6dddaba9caa0d75f4038975804662f6aa2d465f4b39985737a255ec51a3ea2b485bed4ec43f26c50fa940b017df5744e6d26afffcba8917a4ff51217cc7c9c98859677dc2771e50fb4aaa0341f9d1ab9f153308f5294fe0c1e0fde19ddcfa9d1f3e3b32471d59eef805bd2d6bab8301e6402f0de5697674e84be9fbc1c158c42ad559afd98b7a8e73c14f34e759445ba2080449cb826361938f00f9aabffb238a2a0c64b06fc501569baca37821ba7b27920506c56d9887da8bd1344755add809d3f96ccdf8ddafb03d9cd9ca49a6fe52c929f54260529be9d58cb8b626f27b3ac766165403c74bd9bb3a8a12707700edef165c031a6bc57d04011491a77fc88a2b7dee542518c8a91a95a99389c288aa482ce32b8d017b9013577c27a8b6295f1d3a2eb867e70da5755e3a226c47247f1eb017f4be1c1d5ffaeba3918b1ba3b11d22d1ca39035325a353edda5827d73148b1a219c84005bec3c3ff144558adff0554723e197c672e9a044c3b4648871a11848901b753772b47a5d5a3e8e99a375caa8ffce5a6a6a852d1e07a89b9f55a1f13b776330e6c34375a4d59c6b7b43925233e1961ed72343341b9d1cb743afdc90a20444a436992366e95963e02c065e566e042ecfb89baef496752d1b0cae4dcb830301b8f8f7d91e90ec26d5037409b4c6d6981ba55cf9a0381931ad9a120ecf00a6b2827176b5d93f262d3b69709e8eb2d3727a09d8bdf6df85e3a702de070ad2cd2a625732d9798ea73a26ad9e8b3f0ad62d322c0bc017bfd46f138279fb570c10a2692eed1648faf3f7deee6f3c2aa948d20804d4fc06301571f9dc3dcf9e72672b46dd6a371cedbac09c08bd1805b29e4831b6d2691d067da8625b30e62e1e56e966f47c8ae99aae4e5e234848f6742f9887a47e00ce4b65cb15608e20f40a8f962ec2f314c0f1879e673626b04ecd60043d7891ca5d8d2b8a9008aa6cb51911ede68c57721ff9922d0c533071feef3d518db7494457247cbaf9a76b1a0561756ec312335202f81c626c11c70de4f7cf785771451d28a8353155b5890782b09a1999e0b06165f67ec11fbee64d1595c43ea01be7adf06c3ed48ddc1c356e21a02ab646479471350a603ba91a2a12adc2e801783805660082ecb0c008d3cc1934510a5f0c1b450928ff7fd5d6f9f9f84d3ea998349a247d39ff02c77eff02ecf22144bb649ddfe8fb9a35f73671c9259125067fe09f2676b39808db56b66953a4b151721128d3ea12dd24b351a420d54c36b92f6ee13976836a594ec2f328356a96b3fbed870bd5d0fa3972f46594c8bf61a9f2274fa1a8eb03fa82e22264f33718f3035e784d9eef0d793cdc2deaad855a0ffa9c414ca0e6a8ee6e7c9fcd32aa60641bf6eee0536ae87695c99bbb170a5fca6cb3e300c6d40c8d453aeff8ee425d08bb89919a67d4e3e4bff13c4056776ca2a0c8ce39dfd250d676f90cc44ee2ac7578dc507d160e8a561cad8e54820cb85e2987c97c10df5ad0be8ec190623a5ce42f6097c86adea92149193bb24bafef21c3019024c39af51f2e2d5cb1d4e5d9d7a24d2c2eaaa78a704edbb5b94a72806d40fa93c18fbe5c42951bcbdf4ac0cecc5fce73041c9d1704d0f63649ee7de74b13f7316b88c0f1fce2ddc5ce6c51ff4a14cafffafd195240686f50e49222a7ba08c06f11fe5378fafc08e4a08445d0d6826dc9b0be205a6f1ff8df2a2409a1c3e9b8c2aa8065f38e98d90c5375b83b1dce8555ee5ba57ce3383cc7d785fee7e14568cede0bd391b70b83d1b90d5420f24f4e8bcebe9d4f8d8b88bf7de1dc79f1cabe499d6c8f1382af57bc40d18bb22edd6f5e2f6388246f4704f396f6f1d434fd68d3677a79f76f9c11656941a808b2fb5cf3bf1292fd27a4049ac69f6786791d9ceb4924e0903505dfd7803c03dbaf4bd982cdccef09254a48dd475c788db70b54d232804c29b34117f6737617502bce3a15b8f9d10fadff4a36e95aaf6c6c83ddde41ce54b28f0ec456503e943c119e5bb1b9ee747bebad9fd40ea148fbd48d1a6a37aaafc56fbb650c5e5abbf289a01c4942f8cbfce6558e3ab3470d21f8e6b54ab1b6eb0f319dd684c0e3613234882e40f3255db96422d6ac2f5926ebe58cd5e1474f99f1f5190b3a403f7148fc47e480fb372fe48870be4dfa5af1add989dcb9681bddfee44860280f911674ec9aa76b550982f13b71a3e045ca9a5698cc4dd44261aad2b0fedf9f3ad38112c5d549c3625cf95fbb6bf6bbdcb05298c4b6006db247ffda2fbc8d409b792f829f8e0306e53be5b6357c5d7cac085230eeb042aa55afa6456b4688169495c7344fa1bc6536e047d0856908946202bd6d72d2b702599919d4f395c5bb70544ae3a943c94974358b79c4f764a2dbb29a2367ab542156a09ea6572a06063ba951ca9e07bba427600b02dd7f6d708b9527e3fe9031febb0b4d9155d0b6976cd1ad44ad1b4dc84e543fb8665c6854aa3adc05fcdacd8be1a2e6e05f6cd50b7d07be59d2d6f34e2fb1f5b6b3b20e6e28561a73140e274f46f3cd4cd880ea55a3ea9349395d1c01b9f782dd94f709cd8640464f8e8f6c8bbd89d38fd531cdda5bd55308fd0b7b39d4824d39187da4f21856cad5f68ffa24ef0f2d715ac82289648a5b559277657e2716f6b952bb05072fd0a33a1cd1617f5b9aa6b4d430f6901100d24c3cb293a48f4517f94635e7dda1e10bd11c478dde1f23d0f085f6c42b48fba1f2d1b9acbddcee776f5e77ef6ec0ec59c2ca478aa9e8b8393b8f295a1e8ef03a1d740e1e95a8d1e14621fc1a435a4aafadd0130b16cdadd48bbdee39b714ddabf2ce6e28c59ece45de55bc82e2056c27a0cc9a296fa91f00dae8a215ff608194d966022fc892cfdfdd8240d4e4b2940e0d6b79dcd39da60a2b8b963d4ab851120d3effffffd1142c972e2c3df562c88fe8dfbfd98784db7450970db79bd4e2635b38f9969474bcae7232f1e1d86306d82101a2c223047938a014861b567ca77cbbf4b9611855a91709488776e811816625c47cffad6cd4bfa1051a85b1bc11b60f8425128a782d267be87b9587ab46ae4677747ac574ec3435ec58b477ee9bf69037741c45a8641fa12b9b0266044811f8d44c4dd08556a81ff48dbcc6cd68e1c4332eca1b1cdc5777ea473038ccf634e019dbb1dfe24e5918d0df7fac6237288bee1b14bef840be5e00a83a9758a5a514a6f2fa501295dee96de438e451748064fe7e0cb38dcaa6061b2a0d8910ec4ef6af149ec1a6b1fd679e803453cff9cf63aa29b947a79ad99cd114f704e74249885f0ae3ade0c3199a45592b2b11ece2038ea1e5625293c679b588479fa486c48de59c6211b88cc345c9ced97d80d1c6dbdbd0795f5a87c0bc7249c4f236a557fca1062e14e30132e8e628d21b58b02d30050c36131edabba40799b62c38f8b979a933ef86a6cddf7809567fa1f6a260dc83753240fd7480d9285895df06b6b030d45879e5658538b591d9c5525d76b688c8b2c8dbee8bab2a40bb5ccd754649e9413dd63d98f2e2593c6f77b272e246aac79b772a048434366754e0dba922be048e86d8b5cca90044af10b711de84ecd18ff96944eb402e86a2dcc53516092306eb42a27d5f8792792127a8f5c27a2fb7b69c896d9172b7e56e912e2a46815a631511c35345cf217124a45904da7496541fbebfc20608b7afcc8708b7fe11a982b7700dd04cf8bf0192f9d3e932cc93e8d61e712e89a394008d52daf1d2203ba91451e0ef7c6d947ed0e3b570d3242b40cfae338218c33597fdaabcd46fd889b8a6c03cca07e719477d455df91aaa09ed1fcb3be8206cae34387ba6621d2f661db4524217f9f2d0ba044ecd93b0a0284074d6f80ac14a6987cb485f9e87d4eeb91e5e5e59fd4198ec3ff0b089cebb1bf50f66e1e65ac6440f5e98d28ef1d4fb1d9190429cae295f5e4740b3915155f0b674558ae46cfca520ca5a575bd3e04479a4d9ba5a8c362579a6565ffc716ff104df6c2b7b5c8028a9c830b10843929c265aa21980d732e36a2bdd5cf0c500630bff0623e7651959994514191623e79654d805c63f7e9126e077e3f5d236f6efe854c846d789f4364b12a3665894bae798d3650ad1c22e7096338b0c3ea3af62ef74f07c2fec01f00cae51e7bf8e6b78084d01d67320368e1026119de23ddcaf6294b3b48c4ae60577ee2ccb03b296f732643f9b07c322aa4d4e5f5da7aeb28d043aa3ea0bcdb2fbb2938856f4c52ca5bae58fdc98fb746a1367b1a7acdac26628669695e35ff2f587f593bf029123cf07f69f3f1f1bbc16441c33fddf5b7faf978dc42ff72f7b28a25d76cf384c590b4f2b0bd1346ac4bb9cbcb4f62d14a2c7d8a9f519389cf248ba213e01ab0659b31272a965634b4e11c2c2ae15ecc51a799cfff120f4cc3a56467d6df32f1c4305557a4bbc71e753903d353210b42b5c76a2ef82ca09cd964249b8debe76518e4d1bf4610ba458a940bd085a4f943a30d6239cd10e8b977c6fd1c9715ca91f199e1e6b3915eb0986667bd0c7ba141ce4c8c2b9375ffaf59bcd728df39fb3d05cef36aaf7901442f6b0fe57574cf2e6ad993806c3d50af7e71db8ad71e771ae79e3fa53afb4b84f6c8d318ef0051a6ad2ad0c6277389827b88f5c57adabb0758453a904d40405cf564a4779a3ce114f76c577642a7752f6a3b736c2021ca44cb9ac2f9dcd3b44d5c83e366dd992494c64d8d1422bfc600b3eabbbff8ed91e3f9e785734396bde491033439f9016acaddef1fe83a48e397dc914d4d2af1d53765b260d5d0e2a5547812eb589a18adfdfa01d3ecb9902743373ccf7c6665045fde711d8380628765948b8177e7dff06dc3c86e1d12b9c61d7369ec1b3f248d713267a4e0a5066c56f5d11a727fd762c3ad265b2069712ef43754f9c18de50de10acb5ae15fe49408657ce7a375b1ad67486f5265e928e7d7fed9f74c81f78b475717a5d3737aecd0d5f6f72bd3d24942fb0f999d4b642fecf95fc4743d60e76d931cbe55a46ba8f4b862d31f5381aec911305ee3c79eb9407c89466ab526e1800ab9f80cbc33ed0361424ee0e7ab1bcec5506f7b10076201fcd77cf78b182add6285d66f74693554687f4396a07fd8cc274f5c832d868daf0c096a761d41de64aa71d718f71ad46847afbfd2f3c505d6d068eb1c1bb77c2f4dd3913f9a301f0e2ec4bad29c8274dc6a4660ae5111a88de7f6d19a76d257312e8d7e14fd7b18e47c3cd53f46bf6769b8abc23d935b8c1cecd4f4197c958ada09ef6d810116c868c7449935b4d30f2bd3d43955ece58e2130b37d7371fdb4f96d161fc4e29c20d377ad5a3d77ee96a4aea0a5c2ab24a4c95780827ca4b89c53e8b569115717929669df96cd1644f2e63affef5d27faf817c56fa68df806cab5eade4ae7ae07d0ff730c6ee0f1254c08e980630b763ba292a6f942e24500d108360db78d3f54cbe5051bbe393abe147b2aefd40259478b8c706558f055b45342fbd7b158f04896baceda9c9b61604ec03eb615d87db51ffcc4849ca4e112c871d889529f423f928c0057ece9560246398132802296f449f05fcf84da242acf8a6523d3def50e3107ecdf55b1fb43d5cad752c03354dfe6aa81e3bd5487eb4b0d8ffc4dad1784a7b6f3e2b0102f1b9f65472762beeaa16bebe94ef37074305cd28a98ff412ba80e1064700d76fddb36fdfd45ff138b8cfeeb75ed03afc76d824745fac3984256680a1fe8fad3103b446a41a2071dd9f5373afb96320976d319662f9946e06c540dda3f4d2be79eaed5a26e6ca77a0c8132697b17e4050c419d58ea1b1e07f4a7d48bde00155e152913f7284bb7986bf5adad5bdb5f020dd4610656f6bff8cd39871e0c440e703b6aad32100f663b68cf9b4df8be6cf239960dedf73a2f327cf049b3d9767cdac1de02cb7304dc0dd2b133c5374856dca46e1e5ae2e768d1a5b4f9f4368cc305aa97175f575f50aa6c5c6ab440253cb265a7bb57d799a42163fa3792584c796d0885632ed927f3a6ee980279170e11dc507dd394eba3a99d33b027cfdd3ba865ba139af33008bed5b1c4ddfe055bd142035a6f8f2cad643a2ac0e46cc0c64fb1f0ed6227f167a37ab64ca72387d3be3d677550c87860481261f93cafafc4962720a96326c15e3901a67d849840be532a8d6260d6ad451ca7b0a2a9bde7ce358a77e5eb875d0a756246c041f1e5fce9ba29e2c54065358b53b4edcbff7b933f10f85b2d160e06bea5d0caf9ea3244de3b1ecb42ac21afe931423a6c6f51154316e345b936ba2172fc85eebfd027dcce92b931d0ae7d06dbd1b15974854c1a2f71d1f4dc8c55a9ad2aea3e98620fac4af6d78575615741dcae060ed481413f1ff1238ea07dc5b97291ef6f4154543844426bfbda0a01b5e7882210a0bfca4dc40e09f2da544e637e5f7da48ecd0f8225115fe806b10f469350f216fd4b5333f9eaa00947905901a19dbf6574c2a43b75eae030d351ca57128821562543df7b14367e4cd78fd60537c33c02e8949bd4320eae8a9b17bb5c761f4d5880fe709043378d0c0ae81ffd87c877c616d8eea1213089014df42c099c5a2989228c4047f9ae5ee41d0cb3e6b38f93b4f7bf0b942e5c0896122351862e7d93e2cc21ba79a9068e3f9e9e32fb3af1ece0606a09bcb2b053decf6d44e53f0fe5eac7f0749e1d9217d9d89a7aca5e14d2116d87525e14b44f226ccd192c37c24cd54d1b522ecd9b36548aea29c92852df5acee3a384732e1deb4f6012cb9f28d0ab0cd76748eff1ad8fa1469d26e56e0fad4d24b078558f375aadfee321aa89ebedb9c3811ed223de905dbe5b960f0df0927d742f909886079496dc077a63e4e4209febae697abdc1b1e2d0c08be3b061d8053d400ff8f6f996eb21b055f8c0aa0510afba92263738e0caf9cebc20383f0b87b3aeebe7a4a71142cf7e191d6449d650fb601f9ff238160fe85e8281582e65a7dea5b8e48b7564bd9df5ab47ce64660d087fe2fcf223c21be921a3373945e9124f488cee0226344d868adefc6907fa94ee49e7fca9090464aab3ef9df5483952b33e850684ad64e8ea85ffb3fb1269e88f9318d1e3d14c7c06ff7b695369b8969e7c6367a68d4012e8a74a5f192bbf31c5ceae633deba68e7693e86afd018353ab70167b71a9ee047c24dc913253fd6e4fe26bab9e6e7833699c035c43f5624d09b1c88694973e8856b925975c21aa206852bcb1dc7a4615c5123bea4bdfc77ec1ce4a49ecdef9422e5189384d0ae599ae0f30bf6c3526d525cc84f852aab563642629f07b9d7b3de1587b55bc6f1b6917918b61cf8fcdd956648c7b011094b94ca08b321f78107f4aae853d71ced7adbaf9ddb14d8f2681063703bd07eaa804cb80b263649bcafdb47e75ed3e473d48f0e99b9f7f3fd632ef3a2d7268cb6ddb6cc5fb893daa8cab26a1ada9214085c6a6ce4ccea6e4780ea30cf2ce6dbcaea4c3d0699efa2b737b2fc7543a93674b41540efbf6bdb14320ce1569b96d71d7c4df37cf3b55e93b1eaf103bb3e790973899dd6b295ed21dfc690b531d58fbf328e1fc3b7188b5c5ea4edbd72e58a116de04ddaf402c06afb85bac58e47542f367f47ac72e1b8672d2a9b1ff6831befaaca032427eb0f58e09bcde32880b63d01ae0cbb61d98d232ebaf868b3fcfa6e13c3320f37a3290bacd63fd3303f160c5508adbb897a56de0d97154dc5ffd94dd57f0dfe713f7d888948304aa0acab6042d1dc59fd3bfab3572b4947cc0fcb49243c2d214707bf0d3687c95003054ff7e8e94fc9f4c4a24c1e88c1e896ce7b4980e0ac848fca47e014cba90ffb25e62579ab02eb792dfd99ee0503a7d44347599add6609b27f01f03f2436b43b64e3f4f6d2b626a608ae592b7bdb16964e9d15aa839c40a7302db7aef28185829cf7b2e1a25d1d17a82778ccde2cb542af57616e50dcf4052f7f770fa2e4e0cdb063e97583ba52069510e685f8bde8d2dc43e9637ae86c10a706fbf86cd855c6c435b65c1c5b00a52fb2d964de59c18059b026fff0c12378ef6430cd62ebc23fc5b32866f662a52d2cc3d9eafeae23394d65686eeb5a916cc230d84c96038ccc0b0aaf1a4b0075ceafab16f0df0095abe683175060125fae64765ec920077ed2f028c6a62eb20090c6405269dbdb9344ee595acb666e7574385bee14d2a7c94d1c25b57e8e24b45bd6eee4df82254600063322846ee06b8d900ea6573643590337ba131abc1091754805d9583087ed56bea2db038e9023582102e412c790b267e09c80d90dcc941cb718799a580837458e9f33fd551604f3f25bfff3b793de3e7e835827e59a89ec8a4a10e0b668e0facb41d7b4ebe288ed9f627162f245f39be4e384a424238864cc1a28c51e1e14f41d2fc0fdc3bd45b718ba25c581b2c5ac6e3ccc40c64686acdc724fcbae226e9907d9b35417adf7b012632521e4009337a889dccf5e9c19ef1cd9fde61a26f552391fa44a72138d6b7027f1f72511d843482e65a0bfea12da49a139ce27aca1d18e3066e04e1592bbcaa15f86b3c0132834a675414494cb5890770677dbf3dd6f67ec8d9ccf5d94885cc6fe9cd4c21f1c7c1f65ff78b5f30b290229af536e04524fd7ee248e8780fa79959695467a08891ac8b4c9c265245a64a29916fc14df631a0a17d1df86c94480d0ab32cabc265bbdeffa80c5508120596cfe20f78f7008919eccb10b356e02427b5ff7f8fab1b79da304e5e85dfb5c3b1be9ca136b3544501d18f72682af49bf62577ee5c03ecbfe67283ca1590ffe52c45e52b2e2d5fafd6c75a2862c3672cb365fa1a718963e365c1b815e5d4d11b96d8d990efee01b1d385d48f22029b5c7092a261fae3d35142381f32cfb77109ee64df1564fb7423512c2e9ee604884dcc97ced9adf33e5bea72a8dac84796b5befd6a62d0f05a35de5af994ffbbfa6591e1e9b0cbf0a7598bfa8be78172350e4a86dccf120c3ed37ed6334728c84d6fcfdd1deb15699dc60f4550d545b87e75d25754ab090355ec5de5700110edd6851990298215ffbfd03c0cafeff6393170060ad76681ca8ba101ec5b6eda2ac6be3cc36a302768c12be5594e0e22f411de8524ab34730ec7fe11a3afd6b00a2dc0dde35bf564f78674237669159fb3fc6ca2a38af6ddc2ac5bdd0cc9c1b6149207d4b24bb212a63102554a844b2c28e04014fb938fcd971a26e63973c65a62689267f2ec62fb293fbb6ad590b67c146d853420ffb72e3ffd77c75b36b8652c760285d07f251c5ac78b09234b92c64eceedf3d178d654f7f3d869e7591f7e575ef6b220fbf2fd12b23f80c60748a4ea3773988ec0525d2e06c6bf8f9a0990c9e01723bfdea9c91a5f206d2f284e842b1fc12c41eebc42bd48c1590b40c0d46b4c2362416376ed7e702c046ca8f9c728128a04f4b378cc564185763645985e2a70b1a4e73890e03b7d8e5933731a6a9b7d93988a071b7795825ad9c0a7d2ac48bca0edc5cc2844436663734b51f809672907c2a08a9725a3bc2e2bd46de40ff25178291441aa88a896317cf692b35647abf26f9e66d530399a5f2f7478a749f6214203db4f9f6061cafb53b5914eaa29e9b184f803435dd169b10b7433c01165b65bdc83c4d7367d763ec660ee3881fa4b04ed35027dda2dc341d7a4705ac73c296751d58db4adf48d78c273dfd3ae3953db141b3887f5ac34bdff68f699ef8931f66a936ed9c007587fade2f5464afc0d30e78769d06ad767ba82e1cc7141ac7c506a2e229e168fc7c4ce86a7ba48c1a83f5afc2e0604436c326ae5729fba462e5d8e2761981d0f7ce1f24d031a37d26a9ac1c8d699b4b5d3d95ce6789bd83dbaff474cdea021827e09b785b0e205826a6a7679a2414bc643cd5d1b786ab9be8e0bec5659c1b156f39fc4d503408045b0121902d99dabfcfb41384ba112038d37d4e800d4733bb6e0706002ab8647469c8120a393e0ed0e4ff7f260ea7dcfc65e9a9c32b1820c4900f337e5fa2dc35a8d9ce71f3296f17e214ca586a2636c587c5683c48e58441fe08595f163835d37056b6a89ce992747228ed07c816b750fa7f5c075874a6a4ef041a6ee59e4108995481029059f646a6c5715d8a39d42d39f71172235333d0cab308e02df01042729395e912b0b98517be466842feed3950ede19e2f6cb1e1a11434a0ef892d783ae6d965a4718cb77ca31b85c171bb2a738cf3ac53d2a79e6622b81cce271d8536cee40dbd3e19f07d5eab2f5485f78f8ec3c7efeadb4426fd91ee99d08c93a09f2bff1b85b2df798024eb9bd85f02cb404eecdefd3f5ce626102148fe917663d23d32d3701ea5cfde3331baea0fd62adb55796e37f108dd7ffd960dfd35911ac56722a313581a26f4e75243e2d4c545a11549e910a14105b2e2e97b833a6c62d603dd0417eeec12d5344ba4e26bf6f67523a2cec9098136989b515b6bc09a83d339afc12d4f995e42429ebe0ccc7569a880877db09268407685026ef6bca15b119e9b33a81b4057120c790e9a9bed3c4625c330e5f935431d6ec91a126c30828980475f38674d23c9e51c04ed436a2e6ff5166fd0c94c1154428d4cdafd93e8e8b3f7890e1cd3e311c3c04d7a27bad2c38c65b5e300d6205e886263529ef095148b939842ac81821ad610992bfe7a03a47eaff09878ddfe36480dd182e855fafdca9738e12acb1bef950fbc656c2d3ce12449c5b7fdadfc900fcd11080cc1bee8053c6cdb2d43f7396d70ac52d2623fcad47cc3c5769eeef563e325a7c2856d0adc567b5550f9857b9a7f7b534c7f7d034631bd9e42978cde0a3e6d9e20b8fa503b0fb6702082773b4847352d074366c9cd59bdd70da28b94d38f5de4d1726a9957f2a1b65e8c321e3c6d675e5d9623022c9bb3a594d6338c865c7ff15eea29b995a7b148b151cc39ad1b60bb454947a8507ef2c177cae6ced786558cd048bb465c25daab9a54f9ea3c7b72679149c18df5022c1f977a63ac60ca5e0e6351eed4ece202b93ce9dc926cba4ed860142d8fe6f9dfced674d0d5ff53e5480a9a359de1b21e15688e137a1c5fe52d58d7cd6084ed31018ea0c281aee5f2961c8eb6242531bee52b162bc5bbfa832956671fd8228dd954090c7880c849247ec31e2924c4fd15e9fe8bf0342243c0ac782257ae2051e597f6839ae45d1d60c2934d1c5eafcbf1841c579930f53ad88d3942d1577482ed25c74da31e4c60da25e77b4bb066b140dedc944ae70b8b67786db7f5db5e84060356c4b2da03cc12c694727ce01e9706320a675c515098fafde6fbe1ab220bc7e36c3cd3ef3dae3c64a5bb56fda5a4508227aa23eb4410496c73a467720df71ff5f41f39c8b035ca91457325708c0ff91f8014d2b75842945a4c55819c9b9d183be71d9c2eb6476c9d3a014da7f0f61b6016627144853314cd7f69b24d203eb23abee0dba3b6577b675f5c82f2c7f11f42db1f169188585a2b75d5bef8333d4ff0cb5fe106c97d7605953e7e095bf1c4e7362fd88202cbf68d2deeb5591b1b87551c54979056a213a9ec9b49e569a3cd75ef60e8b0ff2496d9aef8590efa36b6f3246d91c263aca25756ac4bf9579ba7ba18c77626e678af93e131758ced51ee410e75237090a01ffc1b018bd4404b04cc5664d6f9dd59e2e9482f1349eee8d6b85e3a0daadba5d6bd1dcfc591dd59779bc7e761715ad8a7bb5b3a535f94face96745a99c398d16c48d07636aacf9c7a1f0fe5c4e9d4627ac8bb15cabcd04e3dbd68331b99fee6002d11970a4bb6bcccd7617cf57976240e04c2401fc20d80d275b63deb3cf6638a9c102b074c48360f5125d48f704b8096dc8ce91bc348924c845f8b3f437fec775446693bcc1e11d40e56dec3ba598f6b6a2f91d6e78a9ed3dba2cc97820c5e75bc7936decebd2e9f98b752572101cd9f5fc18a3bbcfacd035d96f424e4de9c5397e1bf0c9d317587e6737fa3054d357d866dd721caaa0293d95f35a4754bd8821bef61f218c783e7b73dde28c5000ad284a493e6ab5341c9f158bef4bc8560e9c7fed5f33331fa9e66c7b180e1ac77c30e102a78339a8a661abd3bad5cb82be75d800890fb0c26f4f4a24f75e1138a3126ffa085399cca53b57003f0f45d54d448e6452d83309a8e342295fa4cd4d65509f5b8920eef59f69eecbe73b4684b3c0522844f299be1fd36b9a0e8f5cd30c80e61c45f35d5b96442cf10b756896dc431fe96abb59b044766d11f061456c643c2ed4097e022057c5da12490013724f73c94892e13c95a40f22fb6be183e70337ed5c8c15d703f85e469db0eedce64f13d11809abca3bf25588c0ef21244b8a6937f8ac629ef1626a587ab1686831d6d977fc79d0bdb333845eacba227012c6f0cb09c9a03f744450900384823912b04452b0535b4d5c61618f194647b9f13b68c1bbd242e769a07e552a1db1cb3b92a0a948d008c75e5750170a6f8734e2ddeeeecf67f34d637c334930f68d9b0f906416550f0fd35bac56b782b8bd5ce5b62c104eb926dabc373f3688d29dc24fc13a4b31ff520260dd0b57c188e00941abba089c1f9942c2b0314b45105bfaba347d2736bd9a9e006fc334ba3bb0b21d27db4d1abfafe7d8e6200bfaa6b43d483958ffa56c6ee1ec44b64b236515110efa21e8ba633f461c68108b4a11aa58a144ba839b9fe1b5a2c79db7a22802954aff803c86bd0814aed41a81156fa6e7cc4c6aab8af94042fbf61d2501dbb6a19e36703e70f6085348247b1d223aee607bdf1ae9deb7f0f1bd99db2e12388267d0ca6b66e0f42b171be0cb2cd5ae3a57c7286319b5ba1fec2d6f6630f494204057309be94b513504541a62e238e35f192a866c823214801a4f008ad5a500b2282cf3043b7a84fb0d16263f4235669274215b593f181ccbc2af6bf98f7c84ca4facb000601ca0f6d35dd890a231723bfe695e9011688ed9db9231e5c66ed1f1282c53baf00f15b6de16c05012efd69fc4b3d6b527eb0ef7fafa3c99044b3ddbfd28db6dd4a134467e565ca24e5b91c7d2e3b6a3de9198c68114edb1fbe0aa19d7b190958d34943159e454dc4e0288e0e38d0809ba7e156484e51eb4f2c4fb0a348dde3656029472f6aa0794483f6a93820c5cae87a5b948f63a77b02320e93d4062061ffc6119d11161b80ea917b1f9e0286225c39c8e165e0b142c5f53e230a884c8d1becd8099eaebb231a07bc660ed623bfe95fa20636ee15baaa3153b82e0ea7cd2b5ebcf6dd7d5712267c92683000a5cbc0ab7807ade5473fe8bad51d51fdbb920e06fe1ccdb13de6bad543c983088cb33a1dd30c90b92943b39fe4932544d1a1ebeb3c32ae9980864bea4f2b549c47c412d6d46924e970b8e6881be2e45a3ba72a4982cb73dc8f1f467d47adc738f7e8d5da995c08a46de168324ad161aff747e4f7fc431f49ba129a78b0fb56d99030b7e8276f86afce9eaba4e0bbcb20e3c48095a6aa12138a64df1d8865b394a56ad5b6f1f965b5e073cbc8b18d3e2d0833257c01d7564e7af816d1f7742fa775327d358858f1b96281b36b5dde9ab2adf214248fa9f64c16b909a65aff8b93ca364fa5f8b37231464e133222374f7780bd590f13fd1beb1f992ff615bb5483b1d40a45e63c9f8365fe4a7f3eb63cad95ec1bc61c7054b14eeb0a272129faf87b1ba7202b1f5554a6977864a134d1bb2cf2201a2dc789144f33eaa4e916360cd07d567fe26a012b585d2a4aa7367c44391058e18b500cb2c41e6cd4455fa4fb4f5c727e33493d2068a0b9a841e11c59c8a726ec62c45137b10c259d9fdc9fde658a6ac644eebd4f345b846f94269d5cdf7366425fcdf4beec03148d32fb3dcd68b9d26270597e4fb556b154ba2baaf8262db91014db092157ca3c6348fccbbfa3847eafb5bab5814fa21d5dc17ddf53528e4067cad85af3bd1c8afe65a442dd99117eb79a33cd8312af585c8ac17c1269c2066649ec7a0b0e342a45e9bb40a316081abf75ec659b74957fc9cd2434f0a176d06bed374977f1a7d2c24103478aa694c045b12090300dc3a605121841166fc35ee09ab5246377f3dcb79e8bb8807be5e1135ac8ebe0f535742eadfa598b725781b51ca5d7b640d178f66e1bcdf3673f9f033e1f5184ed7204d2afa0e980ba586500928042ce74657995231014b4dd1053423725e9a186b376e4ae1da8574eaa54a60ccf8ce1e475a3681ae87e6ea4c8e581776e0c7e5481df88f60bb731c57e1d644dcea211bf31a2a73434c9a8d12085758a2fb7c0bebd227c3a65d3dc57ca5113525020c11782ab0835b4d26f6938378ca170e4a290be54a3494e19dd6b71cff921d7d6262765063c5f4caaa5ad65e5b87eb4eaf82b2b8da0b4580e26d671113f8953487a5122d0cd9f4f05ffdee7e122a8020796d93614fa672fdd85f5c39ba347241309ac7cf761f914be69f24d3ca16a466a169649b849ce24d895144c8940e042ed775875b284a0d13cf2faac4f71db1cc2185698e185362f579835df312241b8cbd5d7ca1a4bcd053459dbdca7b71b80d29a9c3c98da1e841c274a57329e7ee99c9c7b61e60798529fe8f8f2f77e34ed5405d222b186824c36a2924dead4ff77cafb6064fb8b528c6bb911c72ee3abfd07f9015a9d156bacb5e3cb0fb0a6b615701f798387221d9534885617e46a14ac167a4a227a05756eaef2def302f4091a666418e9169a8b71fd87eb82cf506aba9c1df666435a220af618b68db1d8acfa62afcacfacd5c90b7c16cf31e9735737957ecc604e8bad3f7c901802d6438d083a59c25bb582d027c9a0d8f0ac9080fa3ea56000d784ee828656e58386885d4e069f767fe0c8b45b458372193b00a2bf5a1d26c19dde05f906291dde2deed469b6925afeb229f817f0ac5d39ca4f6d808ac7ff77c3c8f58bf4b9d22f3456d97f5667c93974f3b4ed101e422687ea491fbc522ce72b953ea860df15268049290c229e86be3e21e3c37cba2b358c0a18b7bc18dd2b9c04ba5f29e1661d4015d176f48092f06cbefcbeb4b70d4eb7bab760dd4cde2c0686914efd7ab31289a31c93748b02c2aa455cb74cf52f6bcaf4290ede80e86b367de81e66a77fa6f7f66c4a3b44b85013cd1deb3e7d94af7a68927895e2cf23a35f7941ef9c99005653a6d0a643331f1149ef2fbc14ed1e6d87f7221f98651e71d47238d064aae12f73058c077fa57b0c81bc58be44930147f76693a7e3225fe6a4aff0300139fabf8e49c5430e6e021fb6743f55813c32fb722b8e72b2c121d13ee1738730781384b0e9c58f05b4c965577fa0bb723a0bf5a3d217941c1c21e03c23d3b154c95c27163b345d82061f18ab6c8f762db14d20c995b9f2705cdec0fdfa3f5cc7aa59337db98b20bad24e187c7d2322f3a52cf583fd5171997e9948debb5da9fd9425681bb59efff9fffff8738f1996b20afdad973cd45e49437710410233daf48d8002ddc61e96457f58181fa1908356a9924f790b633f96a86cad114d2855900e5add32e8e2bd2a11a76086d71111f8093db55730ce3a80f9adf139766783afb81742cb09c67c876d6237180c576c3d8fd3e2026a50abb75e94c068b9cbe879ca34dfdb8c782a27801d41d290b4b30762886e72c209d7df7b6835eea0c888f00012db6381d02c4afe7085ddc793f1af459c5692856b35b5f1fa00d02f0811bcd85c91ea893b7cb60635581268c18489c43993676eb70ee20e9fb14263179789d4461c6719307435aa22d8a37bf8ccc60437a86470459c5c1481a44018b3d6a86702deab61ce7f2c0051b139b96936a00f6ff1a86ff3565adcccb1a1c19932be99b2b5f73f0088c2e9bfd8580fedc4c11028308173370bdd604ee2ea9e797e45977cd7c0977c24f9d86b343dd8c2d3975561eb2334eb421de77c67b63f18ee0f1b0c70b6d415a58d2ddc44089b1be82dacb130ef0b7226c790d64a59953c634dcb3c5faa3f75c0b54840086e38524f8f50292da1a4b4a6c5c53c10ff3d90095153bd7ad8016b6b3d6b9378db65fb76cfb5517129d728ab6136a32d92a4f88919d4139199f4d7b32d57d1106f12cc332bdd3ae98f2e7ccf364497f7e649b49b64a02af8d863e103f78047b0ca1adbf4b9284431d24bd916bc70cb0ff278d241603f6f3cac7593d042e99b83b891fb61f39b068d9687ce57fcb7296aaa80fdd1a3b3b4c354875ead071078de8fb9cbd4be021ad7845d27b73d9866d9832f0b4d28b3a94cf4793c2cf550b5ce476906c1a6e3cc2651ffc61e3f80a1ba3c34b8e64536c5980ef117a49f19e29e5b56e769dca61e7648d9796fa72ef16f634822a02a473daa76c383b43b8fb992a3773664ff0f8ea2756fe5c6cddd420749d85b104245ca21aca88b50d2130fe4c3909698d9f98c439da990760f581e155416824a43d0b8ff982a14a901d90677d568c6747a0c771a6195a2c85ce9021bbc2bd0bb64af849233563f84820a76ec75159a63616e134ec0e07724e5468e0844b85b500f8e3272f67c847f43715fad4dd9e362d777e494420923223d4ac5234904e730f71b198e7aa489078b1206e816b46ecf49cec7dcec6aaa347b58d7f8d2403488367a19f8bdd0fc2e05b31c9499d5a9fd079252daa86dd8b3063f67b0f4c7dc038c96219be32586cd1d5f63ce48f705c300f960887ab5da9a7d1d29a80253ee713045d94b04ca68ea5739e5728dac0817c341560ebe2bc9b60b35a4f4aca307ba9d314149ccdf36f90362e8561c08055cc729349dbb137b00981a1d3ac3abd8b2c889d19a13662c2c1915cb2be9c747734d65235dda288befdf054819d7bbf486a62aefe4bedfd13809ffe9783b269375538f2bbe704d044cff0b0bbdefabb79ea222c16523ec949e9abd0c72f603acb30d14d298e8f93c64b8180d1f63fcab502a83860736ebe7b2603d7f873be60de774075da6a75f78d7a19a1953779b5b012fb105c0073d2dcf19733a05e688940233a32c45d8350a7b7eff51c1760f4387dbd972bcb1e691cfc28717602e4b0d08077dde82bb73adf31b199a9e8c4f57592e3e06c07eafc09448e85e356eb1a37873a7d7e514b4ba7370045bb81fa36eddeaa33b5205f03d8f94e7ac42910e1745ad05da1790a2cf753d9f8ce345f20e6fa86951d33aac9dea7345a88a660b770b4e51fb17c4e592c7a54e175900cc0c099f4203dc4bbd787613b4438f741a8d47013f30429fb1cec2bd8bd150f124847f21061aac0d8db1331545e3c62aef25e39b0a0e34905372a8b97aca236e8c3ff1f19f5adf63f676258a0cc99f12f38212710f4be6974deb5be4bdf5bf0580f4c41d6dd20ad1cea1b8d45d4d386d892ea062e9ec347f5fa3b590d121a1274a2a28894a016aad5a4a6c25e27abe1cf5b572b13a07e42995d7aad968a2daf85f6a6522fe32a08794ae814c8c28a3c0aef2ff63cfc6d0eafa6feb769592c1a822b6ae3675dfbcc325db5ea5d50934580a043fcceb64139af0bc815b2f19b28c48a8d9a879c969b178c8bc973bd0507ca9277a27ca26d6b85c67e7f783df4b3253c0be513172a0ce6eb394c1b2a6a241b1e212175527043b8ad00319533df9810d355c3e5e676fbc944c617e95ecce59fff7af14de3cb7ae67352f92afd86a692c86abda9fa586e0049a0d43ce8eb5f7f421639b1403d6c283fea862e3996366724f91e1c8408672ae3472302819a3156aaf4a78c2f34b91590cf3f4e40f5df00f2c61926a6d482641cfa479ae8aa5cc0db6d709e236f2360f2b64b358b976fd3ced9b288aa7efee330e66bc02fc8cdab67fa4cf197612a8754a3e30e8218c7d3742ad1217502872396c418d296c3a4821812745e5e8166e8b0475cc3bc6c01d18ff1b3f80f7270ff3cf9ab5b47b08b54e652a16828a3bb4857b00a2b4351e6961af17c2589927a8f5c77abf5357bdba58437130792bcd92e5cce0cc4c5cc08f2eb53e8b870f39fdfeb105ad1c9f91d8d3fd6d96f2cf515c2ee1ff7c54c48dee7ac24f4c1274d876654707d9cf1bf7bec8e7a21b73f5cd27f56e7dfc83506883e502a7f17fde16ca0489df65448d932a5ab92c5bfc1f5f17c7f7701faaac2cde5b8f2da1e3e4b2ab62a42a4c24505444b07d9e4bc882177b8a3a3fe04bcdaaff60817f33a657fe69247966ddbb73217ed3215aad5879db5895dcebc1ab0b753c25a929dcf576e850a9396de90b9dcfd5bff8a1e2af9719a3263e0913e5bc73dd2a16134928b009c85de5cde162bff9b6f4b012f785451f19c746c3f5cd552c0fda9747f3f5bf02903d50b1e6d8ed13a3671b099d09b698426cc1170bd13db0a3686b96108f6cda34f2b44e407939331ef3a6cf7433c217c1a17cb491744f0dbd593f0a09776d1aaf1561dd8bdbb2656e6a34a48131beb09499158b68749b90dd5d06544b152d50ba01ea5179df2e15e93e7778f9051f217f5c79505d9722f9997c37c1f9cbdcd4c67854946f3667cdbca342a2b669aaf8de42a274521defbe92fb0a600c0234229f868d28c1ae237a758e76fe803f47cb122bb6ca11e04357ca93d6638669c6a39e8b1ac443c791356331025089faf3e85ed07d0e705b7dc342de3ce6d069c092316aa2c04091e2dd42241107d92832bb429e7b3f6d8e8dff70d0d7a03743a8fdffdaae83b6bc66e5f1379152747eb1af36407b113e6f9db085330be5817edeb1829a92e0f2bfd80891c2ae38a6089a1fb164353fdf858c9d3e37b3bab463a0cf2c740ff614feae00b21c9ae7e4631efd56b7157f4f4fc16bf9e487f13455d3ad680ff47d0fb83c73cbd860a5910f24f0736517dc01b1386e5f903e677932af6bb042ac3437b6d1211bf860cb198751044eb5dccdfe621c657dc49ae8b6964865fe3a911c618fc2c8c5d8028e959bfb0eb62ddb361488b518239faa06f164f884a368ea76960ca858bc4b7772679ec84a595adf9219f378d39d4aa4b5928b5ca9a4273fbcabae250e691ffff0b1a04e0d84bc2884817eb04158d4169584a6ab5c0e21244c6b22050902e2d2e2774966de05015fa9cafbd7e7860c05f5369ff160bb83bb73ff7ba57a9bbadaeaba98172ab48ce04c7684ead338e8875aafce33340e8d8d6b1cf87ef41e6061544f29aa4867a8d695ed1df7a9b90c4ea218fedad6134da12b63a23122b1f846741f2458f84c5390728afc1824353513888674816bfef706bf46138447d560310b6a5c95b4ef24957810bd212ffc97b7be9125e8eb3f25026229645fe67c7e1d0a61ebd55d188153a0e5518bfa17be417685a0656d7420c0491d3d5801bd8ae5946f789cbfb72babad31949313d6fea83b2dc938bd0d1242ac367a738571fabbd6b84ed1da178d528bb824ac76b2846a8847a528fbe2636a55f689a704669356f4f39739942c4f6964bb4c1fd8f5818af61328c4b0edf5420698d54a9803a720590ac01710da85e7e209bf64ada8f83abd00738b45048865ae28a7ccc96cb59f2977de575ee531a60d085559f2b94d4e1fd789e50a264e5a15a87fade2917d3ea2d21fba12c9c1f351b82304ad1f3bfca1e8a28edd25dd0e266859546c424f61475c9c3a36731e850365871ee8662f9b10642127cfbc3b9f75033624b4c9d1d23bdcb9b1f13870df478c15a334146eaedb27ba5ab367d6d20bd9728fc4e20d9c1cd67ce4bc22922b10182f83262133665655de869808f86fd700b8bac240925dcc65f485f44a331d0de62d87ada59c9a608707ced014cb291bc6df493dc83fac12dd154f1f9e642c6412f6b5f25d6d43e76a94604d95f33ad6272b5f427bbd845b945ef577c2e4ef252b0aedc19fa7263b39a7fd054faf92c9cefcfff09e8b2ff709de123efe70a8d7e56a22476f3e81e9505f09affdf5babe86a6a238db6aadb8f22dae4348c6087df7130d90261f521af31efc485492fa996437898e4f3ec9da5baa959980ea0b1cf571397575277a3201d380e9383444bd318037bb1f37449b45ec5db4a70488044d3598b3fdc7be6da93ee4c930c661893c7779f0c834841bad30b430f1c43b666037ec147152b42129c45c1206ec162f16a01bd10b099d3e13d9ac660afb5019023f1572e276e21a115ed49ddac62b080d3bbc921bf0a56117e1bf558118f76df06ba47c2919cad7ee6f34117bd6dbb552829e3aa351eb6a029d826782ab3b3cb607f0426fedefe1529589c88b5c61ecef2d14f1c763bb03890a7006174dac91bfa829730e8214d3331fdaaac2002c0dc16bf5e52fe4f5c93860d71a41121c1bd6d8a82e3ca1796e8c9d83e85fca332404082b2504453056c69234f57519c95ef572e77ca79e94c32685da77d3215726d144dbc38342bad4d8df8f93185ffcbcc5cc3659210c837331dacac9c4a0294fbd04c54c8cd8afe0e734dc6df982b190b1fab9ed0e2052d70ec186370211eca8ba60c9c8d2f986dd41b45affa51f68240ca204ab784e6a10b830b6cd3502f03d7fdaf58d62dc2d3f8089b91815eddc4810cede2d88fb8c8acab51e022072de4f34e443f73477976310a892a71798a962e28be5e4e0cd3ab5e7d81b186128cf6f5911d02459fa1cc2d5b48b20da0542b06e1fb17ae08b97d26703ed61db0ceb410154bba16429d6a9c0c4d6aae0a1a052c7bcab0663c3424068baaf4b86210e558856e2fde4aafc95256fb88dc0e5c31ac4e232f89dfe08d81c810937373665a24ce937653cefeae456fbc2d6d78e2ecb37ba22aa7dd712527ac674e3c068f0e023619cc13e7f975c9a8855b6585fc37b0a56f7d5e702c519f12945aa27539f1b5995d91585c9c03bf7f9f1831b8d04efe569682b5a3bb5007d0cc5ae4183c1358b075964dfc703b22810b07d204c5ec05e209687864886bf7d3c9d5059bf413e6ee84ca0079686631b1b93b4e90edc4a0e8c1430b97002a71fbe3cfa103796b76c68559db316cb4cb7288ec5cd167b9c67fcea2c4d4bd07ab565e79327e8ed0d09488a5830dce00a637eb9cac28deb921a6debfea47bca2fdbee425da584cc135221ece343f2d4191ba127a1af43b9e6fea30527f0d84145c4d189ca67182d65f375bb5e324d0fc69d1a5f56341f2caa2f57f1abbdd9acb7f9210deb1472120eec33cd9d92fe0f7e7e4a5d4ab2ea872d734c0817bed474bc69e7970a573c4345ef8f880a370ec32a636cdc9dd61ac2838ff7e3238d1fdd2cd81da5dbd3eb0e69d5f726a05e83d6b613b2d026173deb5ee5757cab5c3ab2d94f1df572d7106eb84d35f6f4cf4be7c24275c4864eadac56fdffd03f46a0df58b8bbd1877af8f8ca3c20480d120a34bb7b76e7fc68644ab737cd6c7cbc75eb7961952ad577de64a44d62d527e7b84c25c7c0faa392b34b356770885fd0be3d9bb686e5772219dc4fe2e448f170011be915a31be05e04f18febb46040e6862fb2f24f15afb169d4c237d969bba140f63842c0cf67eb9de1f54aa0cbc08d17644e7ce35d69d38ae9862ea0c2eac199328d6584f44adafca5a3d2afbaa973c3a7fd03f55f9167c0fa30dc1ed0c15f4e42787e05604cfc31dcb46f6271ce0d71a4f23b6fce5efd7e086190464c37eccb1640b6dd97047dee969a00e92df49d40b1bc854a8eae3999665c76d5d0f73e2a4761ba1de1751ea4b8d09daadf366d269152d205a46448cf9737306bf8139c422904d9b2d3468e06b2f8d95d6e60ffd35e0f3edd4ec6711e1347e5ef84b3db39ddaa557bf629b6091543af699893760a2a78de5eabe26e626724d060c0cb90ed47c9127be29d755dc6ed5f6330f7073dadbd5cd9c652544e8d9d52f8416c9fdaafbb8d430d839741db14f5fcfcc9e09163d7456655693825ed7988f445710e4e06cd78e89541f17df7ac7af487fbf3132b5b1f7ddac0307855af4d4300f3b07df2ccd6d62d07d7c7db911fe3ac73f4ce30136317bb48592c50836c4756efd5326659a18253e1cae1ee9f9c35fb8a698253d69b6d3b65fbd18ff05eaf81e698bf2f996f580a8a76443e3fa23f971f7fa635a50347d8bcc7dc312a8c56bd365db217fa4389ccbdb48ea4c4eaaa3b3efd15b3de6741756091aa8358e504c2cdba250026b59157e6a3ae56f43c8d4d03b64e0451e424827a7b51b6ca0120ac9efef3ee26a699d1c2d325e2560d86098fd125a79df1245e5e70ed0ffa72a0cbf5f6204b4d6c5cda494701518b95444c2a8288b59c121d56a04c4937d129143c6fc800b339d742e419f85ea6c7cabce03772fa76c4d0bcac53201df4371f762fba58e48f5b1526c01a22e44a2f472c3e8f2c634998eab5fa94c0c58b4a3d1ff039d4fb5b6d2bfb910607cffe511388d63d805695219ec0501484ec9eeae3c54726603883ea4bc1241ea0a7a8881de9e19742e362accc969096949a03bf8b60ccfad8e901f3d4fde2dbf02f8f31722e39d7b5f6ef7dfe260a13e92094391a76cf8a579a71d21212a2e3b20dda73a6f41496afb1df7ff686c56ffbe4cb1b2cef30d90877a56d6e577ee5a0bbaf8cdf3d467cfea8d909662a1ebd07d8b0e530597911995732495802a74b83e959bea3e872d6c7d32434b25050f19879603edac912935a32061132eaef85d3ebfe2a2d6dac26859197eb28c184678d4cad2c679fd774f1757518098e9e59c77a746cd70f7ed18831d832c943902425b07de4348ffb489af228ce02dc1b532eb3e46c749f99e54fb17ed70c87b885df13b2065cd65019abeeb071110dc2c5f6bc922de6f9ef89291733f886ac8facbfa2c7019e0ca3525a1b9dec56640558256585a819ca17e1390394ec9000d7019576d1e71dc5d8105deca68abb1ea2de44bc59e100e46ba6a0c70449a79f9d46fc09e0aa9ebf66c18b4b0a3107b20e0b8c9753d4126a23dbe1328843aa7b82604548509524a1531335f9c623e8ba28975de97fc9617c25c0fb5cdd2468fe2a14389af1b25901c95b3107c2407e2e3fb54e62954ef52b73b18af9984aa6852556e7d0566dc46c46d969e0219e4fb7a3910e1d181cedce0c6dd193f481f0ef83c9762a2776768144afce34e21f5c503f1e4f47571631eb39866ee6d4b0eed5de78826d7ff01fc699e2d3dd92314d43a98b683a55b7de6db85cd478af8d0bea2b1d01c34b4b75885c63323e9b6e5417821b813f1e8ae8291b78eadd1891b6d692459f24da8cb5175cb844aa103f3f68659f90902a52940fe0e558022d56cd24ba662e14434c77b56422cd38d6b67f0356a9496643dc05dd8854fb11e10dbea579bb21df44b440c35af25eb4beefe4f71dcbb8bf670fc5101cee9b635dfbdf0bc1d349594b79e17a5c0db1e8c418e2a365c14b1f22f7f1bec893c10d15995de9d5d2d706d4e6edc88ad1a7416184dcff1a15b1a93b79844fcbcb91876c8bcb37d891f2bb5980108730c90e6bfa7917d63dbee1d30d9dc18818abe1f84a30f293f72f95be7889eba8af3a5aa0b353d7bebce8cd387a44413ffc5564bb0a6b1be2b7e7f357627767463c8504435c26e439f567cdd5caba6df564c562ff8e5e8de2c1edd83b477e7030f66056232716c6d383359dd67697475494ba9e83d73804bb6695d4231fc8f5f129317590df4fda7f14e171f2ba2ec9409d2b583be2d4c6568cee8141196d269d68f37ca835d9dea5bdce7ee39a3b47e6d16db1a47eb680254470ca5978fa6ee741cb8df04e2441fea153ba6cee70cf65a644b90448b082f47afc10b0ef37eb75d465af8e0cab152a51c7d3b4f5ea8565e1a7cd2e7fcdc2e5df72b263adbe96ff5b128f0aec9ce9e523fd9c843fc94b2335f196a04e5d41f2e32cbeb24a02cc5aa29ba57fdfa81644a711e9cf1fcc67410679970cc3c38fda70e5cb10cd8ebb572ef44e5761cba80e69d3f966bf37a6b3d4cb579da7bfe3592c24fc716bca13e00baeff319e1ab0809080b2f5ebb0e91af035e243b40e069bb116986b95cd0b0abc07651531ed1e0ccbc8ef53469abc86a0771e6b95be48aebba52b8f1b710dc8f829cf4d9fb3ef10267c4f38d9035cb216404cd40eaf36775dd7048904f65ae8b60272510ed2101f166276c4b76aed842f888dca9c19fd13321695dfc69a021e6a414a8ad4ed9e55048f4dd0ac12022d38afa96d0f24484e9a6a4db0c0b78975e364a344a34cc0dde36cb817819ce4b1d5dc8eb5c60ed63ee9e9602707656388b9f6e7bde3c7e324dd512899ce85aeaeb1b93b6b48d8bbe856df1d5d079fbba3e3678ace89dc5cfa31ea28b19c0691b61fd9d43d21d80f8802f624adf5dd04f404940631ab551546956afa6aaaf1372f5f3192ab089b0617b259180fa286815470ab6af51805f69dbb4d69c07e6a8341b71b02bbcf5a5bfb59c9ad1fdc91353ff3888d15c434028277a2998fdb9265d132a7ad39c5d8702b396ed263fae875499e149a25fcce8cd3ca326c26e2e4ca8e7ccdff2896c5703ed7dcfe2d36e500705f20d853f085d1edb91e79db33a0375e4c7e1b906fd11a098f6db3d64061da0ad8307a6184e2bff1fe48f95cd64f19e51ab01da4188a221e57edfd39a4a0d27e9bd90203cff583ce9b481cf9eddc92addf34ddd80ce2c518f2528c8ac0769f315f506a37155bdf0a1258a2b8d99776d4dcb494a607c76a18fb3f751c8278acc0d49eb20e74f608f471409a855f73097c7b1ba7cd99f803029fa1258eadaeca410566ffdc00742eab6214f7fe80ba814c752d675dc10e7e5fb40c6dd39a0806d02306dd9c6b5bced5a76d0ff2dcd3edb14dc1a568cfaf692d821324f65ca969680ceb1d2832f81a85afa3f4da687c1900ec48820bd8e6bd8ceb434eae70e1f4148242bc5f7f4b5b602fe2d4eb840f2d412cb2f0abe551b17aaa4aa89127049bca22b21823015e0843846ad2068d99b98947860388ab5a190f1ced42f9729171ef0ed345fb1f08c08291e83885956c548523661f71720953232a600bddfc661ad1d46dc5d0ecb8c28044ebcb8c366776e03ef41b956c0d586911fc0e3a3d55d86d8d1b57c979cd608a351fb6c8958d8e7fa0a3808a066607c58fc205466f13a7589b8306efd93891ccb46d18a24bc168c0f30c5b4a46be56957f22c6d5cb119ab194f713f991b0eea576d0b14f66ae0b4dabd4443666e97284709c7974312812ca6dc8d8674cb5fd31f27ff54ecf3fe0d79dc35568331eddfb4ce5d352328d4cc7eb3d3c19ec28166ac92f68406bfb0056e4c9909c08f9884dde6a8f550b25b39b9eacbf2e7c55f7c46858c2ba7b9f84f250cf0a14e072747f2d5ea27791d58962b3041e64037a1713dd31b1fa11b448e6be594d78fb5e323005fde7e915ff4088b5e6273861221cdf8b6a694b9a9f72b341b210df3dc4ba471cde14bf45937d579dca09b354c788fbf268f173fd08df6f220256aa63d7871d5362a790c8b475576ab6834c8521378e52cdcd296eb246f8f6af80a6fa52f7a58bee9ff13aa3bcb625b6acc7cf5ca051ded673eae445eed3b404175b2bb8a7c7f34fb10cff42da524f1e96843286769a334869b24fedd986b331fe81496de0d99a8ec05f09a401207f07dcc29e677d2923768901181942bdbff05c7ec2734df3be147c80db3d1ca291f880c5e261ea69d95c11b203c64e17efea58cedf14fae79e06614a27731751024c51f31cd5db8287b0ad308290950ac859283fcc6aba60d041201b36c366cd48fb59079cc4dd81d649d0d31b512e676ca10c639f18231519cd50caca87898aeb762924d0716691219f375c6d3f01d2db1cc3587
def rareN : ℕ := 33841
/-- Parameters of the block closures: values, how often each occurs, and the choices in the order of the codes. -/
def parV : List ℕ := [42000000, 62000000, 21021000, 31011000, 31021000, 21031000, 22000000, 41011000, 21041000, 32000000, 31031000, 61011000, 21011000, 11051000, 41021000, 41031000, 51021000, 122000000, 21051000, 23000000, 13000000, 51011000, 51031000, 61021000, 52000000, 11041000, 71011000, 24000000, 42020000, 82000000, 31041000, 42030000, 21061000, 41041000, 81011000, 32020000, 43000000, 21040200, 11031000, 31051000, 11071000, 121011000, 92000000, 222030000, 23030000, 32030000, 62060000, 12030100, 111021000, 61031000, 101011000, 51041000, 152000000, 72000000, 31071000]
def parQ : List (ℕ × ℕ) := [(553, 1), (381, 1), (316, 1), (297, 1), (284, 1), (252, 1), (245, 1), (187, 1), (142, 1), (135, 1), (116, 1), (110, 2), (97, 1), (77, 1), (71, 1), (58, 1), (52, 2), (39, 3), (32, 3), (26, 3), (19, 4), (13, 8), (6, 15)]
def parK : ℕ := 0xc2ddba6670660369fa9fc5e71f0aa335520864e172c67e1335953cee35a69f9e3b9a7d61ad0172d696ff436c076935967c05518cfe16e58d8dbaada8c77016c54298bf80af7ee80aaa1065e1b784fc5807a28d23166f0d73333ce986f9dae03e0d63594e63cf5a13478f31e4a2c05396aa2a50ef4d276cf0600c01168892dd6aba3149a8c9abcdb6c0f1cc4d35d9e5d88fa4e679bbdebd599e2871515511d1e5e04d2fc8e12d4f5562ec3660a4a97672091e4150da442c40a4e791b6a64d88fb9e2e3b1f4307928431058f6615a1d98fc1db7ec042d7d60fff1f3b43400f478a5a0c0145ca412118aa99e253a12a4eb8a18bd4e02e7aaf0d8f82e1bff263555ed99db1f589d9e2ab50cc9aaf333c51da19007c407d2f3d6694916d63b89065c5ee5226530158ef26f42c02b94311e6755d5fcd16bb91db8be9de06498abda2eaa2a38fa022b0f12572b331e5dc5c5342bd2092d21d57f2855375d72346785cbb1309cbb8d526a1662a00009cd239702f32e
def certN : ℕ := 635
def bigF : List ℕ := []
/-- Tables with two open entries that are reached after more than 255 steps. -/
def longF : List ℕ := [1284557614555176043315975, 10039931024011310661895, 38076389015787812487439, 642260308790499273376527, 642260308728926622221071]
/-- Start tables: number of open entries, code of the table with its first open entry. -/
def starts : List (ℕ × ℕ) := [(6, 618970019786840514226290951), (6, 1237940048511004115896369415), (6, 1237940048508752316082684167), (6, 1237940048511039300268458247), (6, 1237940048508787500454772999), (6, 2475880668868822712646369543), (6, 2475880668866570912832684295), (6, 2475880668868857897018458375), (6, 2475880668866606097204773127), (6, 154780283844787295666569479), (6, 154780283842535495852884231), (6, 154780283844822480038658311), (6, 154780283842570680224973063), (6, 9905938165924523261684875527), (6, 9905938165922271461871190279), (5, 2478297930505010772441301255), (5, 621387871572436760465244423), (5, 1240357891219700866286354695), (5, 621387871572507129209422087), (5, 311902879914108988925673735)]
end BB5.Engine

namespace BB5.Engine
open BeaverBound BB5.Lane BB5.Sem

set_option synthInstance.maxSize 1000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
/-- All data of the slice, computed once while the file is read. The kernel checks them below. -/
noncomputable def dat : DataP := eval% mkAll dsA dsB dsC dsD dsE dsF starts libP (prU.map fun i => prsP[i]!).toArray libF (unpick (freF.flatMap fun p => List.replicate p.2 p.1).toArray rareN pickF) ((unpick (parQ.flatMap fun p => List.replicate p.2 p.1).toArray certN parK).map fun i => parV.getD i 0) bigF longF
theorem bigs_ok : ∀ c ∈ bigF, RegC c := by
  intro c hc; cases hc

/-! The checks, one kernel run per number. -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cC : PLift (∀ k < 60, clK bigF (zK dat) dat k = true) := ⟨by intro k hk; interval_cases k <;> decide +kernel⟩
theorem cert_ok : CertD (zK dat) := clK_ok bigs_ok cC.down (by decide +kernel) (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cP : PLift (∀ k < 300, piK (zK dat) dat k = true) := ⟨by intro k hk; interval_cases k <;> decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cT : PLift (∀ k < 24, taK dsC dsD dat k = true) := ⟨by intro k hk; interval_cases k <;> decide +kernel⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cG : PLift (∀ k < 120, grpK1 dsA dat k = true ∧ grpK2 dsA dat k = true) := ⟨by intro k hk; interval_cases k <;> exact ⟨by decide +kernel, by decide +kernel⟩⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cS : PLift (∀ k < 20, ∀ j < 8, SegC dsA (zT dat) k (20 * j) 20 = true) := ⟨by intro k hk; interval_cases k <;> (intro j hj; interval_cases j <;> decide +kernel)⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cH : PLift (HighC (zP dat) (haL (zT dat)) (nthD ([], 0) (zC dat).length (zW dat))) := ⟨by decide +kernel⟩
theorem starts_ok : ∀ s ∈ starts, okA (s.1, 1, s.2) :=
  starts_of cert_ok cG.down cP.down cT.down cS.down cH.down (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end BB5.Engine

namespace BB5.Final
open Turing Turing.BusyBeaver BeaverBound BB5.Late

/-- Late halters: code, block length, rounds, rules, steps. -/
def lateL : List LateP := [(11148859615664, 3, 1454, [⟨true,3,rr [(6,1,0),(7,0,1)],rr [(7,0,2)],[0,1,1],[0,0,2],9,[],3⟩], 20795),
  (821675220122, 2, 101, [⟨false,2,rr [(3,0,1)],rn [(3,0,2)],[0,3,1],[0,0,5],34,[(2,2),(2,2),(2,2),(2,2)],9⟩], 14388),
  (821417921759, 2, 93, [⟨false,2,rr [(3,0,1)],rn [(3,0,2)],[0,3,1],[0,0,5],34,[(2,2),(2,2),(2,2),(2,2)],9⟩], 14370),
  (11147058527312, 2, 837, [⟨true,4,rr [(3,0,1)],rr [(1,0,2)],[0,1,1],[0,0,2],4,[],3⟩], 20397),
  (7176131901968, 2, 198, [⟨false,4,rn [(3,0,1)],rn [(3,0,2)],[0,3,1],[0,0,5],30,[(2,2),(2,2),(2,2),(2,2)],10⟩], 15270),
  (7970158872866, 2, 39, [⟨true,0,rn [(1,0,1)],rn [(3,0,2)],[0,2,1],[0,0,6],34,[(2,2),(2,2),(2,2),(2,2)],12⟩,⟨false,0,rn [(1,1,0)],rn [(3,0,1),(2,0,2)],[0,1,2],[0,6,0],44,[(2,1),(2,1),(2,1),(2,1)],10⟩], 10706)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def cL : PLift (∀ k < 6, lateI lateL k = true) := ⟨by intro k hk; interval_cases k <;> decide +kernel⟩

/-- Every five-state machine that extends one of the start tables halts in time, has a finite certificate, or extends a table of `openC`. -/
theorem leaf_tree : ∀ c ∈ ([7207276679, 9008365220, 10809453761, 12610542302, 14411630843, 16212719384, 18013807925, 19814896466, 21615985007, 23417073548, 25218162089, 27019250630, 28820339171, 30621427712, 32422516253, 828503651375, 1622783697956, 2417063744537, 3211343791118, 4005623837699] : List ℕ), TreeR (n := 5) 47176865 (tabC c) :=
  tree_of BB5.Engine.starts_ok (by decide +kernel)

theorem open_ok (P : MachineOf 5) (alive : Alive P) (hx : ¬ ∃ c ∈ ([8118191086496] : List ℕ), FitsC c P) : ∀ c ∈ openC, FitsC c P → RegCert P := by
  intro c hc hf
  have h : ∀ c ∈ openC, c ∈ ([8118191086496] : List ℕ) ∨ c ∈ lateL.map Prod.fst := by decide +kernel
  rcases h c hc with h | h
  · exact absurd ⟨c, h, hf⟩ hx
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
    exact late_all cL.down (by decide +kernel) p hp P hf alive
end BB5.Final

theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro P fits hfits hs alive order hx
  obtain ⟨c, hc, hf⟩ := hs
  exact BB5.Final.step_of BB5.Final.leaf_tree (by decide +kernel) ⟨c, hc, (hfits c).mp hf⟩ alive order
    (BB5.Final.open_ok P alive fun ⟨c, hc, h⟩ => hx ⟨c, hc, (hfits c).mpr h⟩)
