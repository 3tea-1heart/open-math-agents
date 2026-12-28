import OMAReductions.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1
import Mathlib.Tactic

/-!
The machine `1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC`, known as Skelet 1: the last of four parts of its run,
up to the loop, and the finite certificate that follows from the loop.

The tape is written with a few words and with numbers that count repetitions of the word `x = 110110`. Shawn Ligocki found this
description; the words, the strides and the uni-cycles that shorten the run follow the Coq proof by the busycoq authors.
New here: the right half of the tape keeps strides that are still to be carried out (`E`), with the exact number that is possible,
and the kernel follows the run on these data. The run is checked in stretches of 24000 steps of this engine (`ck`). The state at
the end of a stretch is computed while the file is read (`nxt`); that computation proves nothing, the kernel compares the states.
-/
-- Credit: busycoq by Maja Kądziołka, Jason Yuen and contributors (MIT licence): words, rules, strides and uni-cycles of Skelet 1 follow verify/Skelet1.v
-- Credit: Shawn Ligocki, analysis of Skelet 1; Blanchard et al. (arXiv:2509.12337), BB(5) and the list of special machines
-- Credit: @aliuyar1234 (tables of moves and their runs, Constant14.c14_ge_5.R1.H3)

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

abbrev Program (n : ℕ) := List (Key n × Move n)

def Program.get : Program n → Key n → Option (Move n)
  | [], _ => none
  | (a, m) :: rest, k => if k = a then some m else Program.get rest k

def Program.flip (tb : Program n) : Program n := tb.map fun (k, m) => (k, m.flip)

def Matches [NeZero n] (M : MachineOf n) (tb : Program n) : Prop :=
  ∀ k m, tb.get k = some m → ongoing M k = some m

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

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

end BeaverBound

namespace BeaverBound

open Turing Turing.BusyBeaver

section Symmetry

variable {n : ℕ} [NeZero n]

end Symmetry

end BeaverBound

namespace BB5.Guard
open Turing BusyBeaver BeaverBound

structure Block where
  state : Fin 5
  near : List Symbol
  head : Symbol
  fixed : List Symbol
  deriving DecidableEq

def step (tb : Program 5) (c : Block) : Option Block := do
  let m ← tb.get (c.state,c.head)
  if m.left then
    let b::bs := c.near | none
    return ⟨m.state,bs,b,push m.write c.fixed⟩
  else return ⟨m.state,m.write::c.near,c.fixed.headI,c.fixed.tail⟩

section

end
end BB5.Guard

/- Tape patterns. -/
namespace BB5.Guard
open Turing BusyBeaver BeaverBound
open scoped Classical

end BB5.Guard

/- Runs of a table. -/
namespace BB5.Guard
open Turing BusyBeaver BeaverBound
open scoped Classical

section

end
end BB5.Guard

/- Numeric runs of a partial five-state table: tape halves as binary numbers, with a counter of left moves. -/

namespace BB5.Sem
open BeaverBound BB5.Guard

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

/- ### Halting side -/

def posOf (c : NC) : Position 5 := ⟨c.q, canon c.l, c.a, canon c.r⟩

theorem posOf_mv (m : Move 5) (c : NC) : (posOf c).move m = posOf (mv m c) := by
  unfold Position.move mv posOf
  cases m.left <;> simp [canon_push, canon_head, canon_tail]

theorem posOf_start : posOf nstart = start 5 := by
  simp [posOf, nstart, start, canon_zero]

/- ### Loops -/

/- ### Exchanging two states that the table does not use -/

section Sym
variable (e : Fin 5 ≃ Fin 5)

end Sym

end BB5.Sem

/- Finite two-sided automaton certificates for a machine and for a partial table. -/

namespace BeaverBound

open Turing Turing.BusyBeaver

/-- A finite certificate for a machine that starts in state 0. -/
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

/- Search over tables with this conclusion. -/

end BeaverBound

/- A run that repeats (same state, symbol and one tape side, the other side equal on `h` cells, at most `h` moves to
that side, `2 h ≤ p`) has a finite certificate: left class = the last `H` cells, right class = the exact number on the
right half tape. -/

namespace BB5.Sem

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

end BB5.Sem

/- Accelerated runs of a partial table: directed configurations, blocks of cells, run-length half tapes.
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

/- The accelerated run: macro steps, sweeps, verified shift rules, and the theorem for late halters. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver

/- Evaluation helpers for the kernel: each equals plain application. -/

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

/- Macro steps -/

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

/- Shift rules -/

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

/- The loop with rules, the certificate check, and what it says about a table with one missing entry. -/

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

section Sound

variable {tb : Program 5} {T : ℕ}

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

end Sound

end BB5.Late

/- A run that returns to the same right half tape while it adds a fixed word to an arbitrary left half tape has a
finite certificate. Neither the start-up phase nor the period has to be small: only their existence is used. -/

namespace BB5.Late

open BeaverBound Turing Turing.BusyBeaver BB5.Sem

variable {tb : Program 5}

abbrev num (n : ℕ) : HT := ListBlank.mk (canon n)

theorem num_cons (w : Symbol) (n : ℕ) : num (2 * n + w.val) = (num n).cons w := by
  rw [num, ← canon_push, mk_push]

theorem num_zero : num 0 = ListBlank.mk [] := by rw [num, canon_zero]

theorem num_head (n : ℕ) : (num n).head = bit n := by
  have h := num_cons (bit n) (n / 2)
  rw [show 2 * (n / 2) + (bit n).val = n by simp only [bit]; omega] at h
  rw [h, ListBlank.head_cons]

theorem num_tail (n : ℕ) : (num n).tail = num (n / 2) := by
  have h := num_cons (bit n) (n / 2)
  rw [show 2 * (n / 2) + (bit n).val = n by simp only [bit]; omega] at h
  rw [h, ListBlank.tail_cons]

theorem num_inj : ∀ {n m : ℕ}, num n = num m → n = m := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m h
    have h1 : bit n = bit m := by rw [← num_head, h, num_head]
    have h2 : num (n / 2) = num (m / 2) := by rw [← num_tail, h, num_tail]
    have h1 : n % 2 = m % 2 := congrArg Fin.val h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · -- all digits of m vanish
      have : ∀ m : ℕ, num 0 = num m → m = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | _ m ih =>
          intro h
          have h1 : (0 : ℕ) % 2 = m % 2 := congrArg Fin.val (show bit 0 = bit m by rw [← num_head, h, num_head])
          have h2 : num 0 = num (m / 2) := by rw [← num_tail, ← h, num_tail]
          by_contra hm
          have := ih (m / 2) (by omega) h2
          omega
      exact (this m h).symm
    · have := ih (n / 2) (by omega) h2
      omega

/-- number of a word in front of a half tape -/
def wnum : List Symbol → ℕ → ℕ
  | [], n => n
  | x :: u, n => 2 * wnum u n + x.val

theorem num_app (u : List Symbol) (n : ℕ) : app u (num n) = num (wnum u n) := by
  induction u with
  | nil => rfl
  | cons x u ih => rw [wnum, num_cons, ← ih]; rfl

theorem wnum_div (u : List Symbol) (n : ℕ) : wnum u n / 2 ^ u.length = n := by
  induction u with
  | nil => simp [wnum]
  | cons x u ih =>
    have := x.isLt
    rw [wnum, List.length_cons, pow_succ', ← Nat.div_div_eq_div_mul, show (2 * wnum u n + x.val) / 2 = wnum u n by omega, ih]

theorem wnum_ge (u : List Symbol) (n : ℕ) : 2 ^ u.length * n ≤ wnum u n := by
  have := Nat.div_mul_le_self (wnum u n) (2 ^ u.length)
  rw [wnum_div] at this
  rw [Nat.mul_comm]
  exact this

theorem wnum_mod (u : List Symbol) (n m : ℕ) (k : ℕ) (h : n % 2 ^ k = m % 2 ^ k) :
    wnum u n % 2 ^ (u.length + k) = wnum u m % 2 ^ (u.length + k) := by
  induction u with
  | nil => simpa [wnum] using h
  | cons x u ih =>
    rw [List.length_cons, show u.length + 1 + k = (u.length + k) + 1 by omega]
    exact window_push _ x.isLt ih

theorem num_surj (X : HT) : ∃ n, num n = X := by
  induction X using ListBlank.induction_on with
  | _ l =>
    induction l with
    | nil => exact ⟨0, num_zero⟩
    | cons x l ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨2 * n + x.val, by rw [num_cons, hn, ListBlank.cons_mk]⟩

/-- the machine that stops at missing entries -/
def stopper (tb : Program 5) : MachineOf 5 := fun q a => (tb.get (q, a)).bind Move.command

theorem stopper_ongoing (k : Key 5) : ongoing (stopper tb) k = tb.get k := by
  obtain ⟨q, a⟩ := k
  unfold ongoing stopper
  dsimp only
  cases h : tb.get (q, a) with
  | none => rfl
  | some m => obtain ⟨p, b, d⟩ := m; cases d <;> rfl

theorem nrun_of_run : ∀ (j : ℕ) (d : Cfg Symbol (Fin 5)), (stopper tb).multiStep (Machine.init []) j = some d →
    ∃ c, nrun tb j nstart = some c ∧ (posOf c).view = d := by
  intro j
  induction j with
  | zero =>
    intro d h
    obtain rfl := Option.some.inj h
    exact ⟨nstart, rfl, by rw [posOf_start]; exact view_start 5⟩
  | succ j ih =>
    intro d h
    rw [Machine.multiStep_succ] at h
    obtain ⟨e, he, hd⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c, hc, rfl⟩ := ih e he
    cases hm : tb.get (c.q, c.a) with
    | none =>
      have : stopper tb c.q c.a = none := by simp [stopper, hm]
      simp [posOf, Position.view, Machine.step, this] at hd
    | some m =>
      have hs := step_move (stopper tb) (posOf c) m (by rw [stopper_ongoing]; exact hm)
      rw [hs] at hd
      refine ⟨mv m c, ?_, ?_⟩
      · rw [nrun_succ, hc, Option.bind_some, nst, hm]; rfl
      · rw [← posOf_mv]; exact Option.some.inj hd

/-- cells far on the left are only shifted -/
theorem far_shift : ∀ (p : ℕ) {s z : NC}, nrun tb p s = some z → ∀ K, z.c - s.c ≤ K →
    z.l / 2 ^ (K + (p - (z.c - s.c)) - (z.c - s.c)) = s.l / 2 ^ K := by
  intro p
  induction p with
  | zero =>
    intro s z h K _
    obtain rfl : s = z := by simpa [nrun] using h
    simp
  | succ p ih =>
    intro s z h K hK
    rw [nrun_succ] at h
    obtain ⟨y, hy, hz⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp hz
    have hc := run_count hy
    cases hd : m.left with
    | true =>
      have e : mv m y = ⟨m.state, bit y.l, y.l / 2, 2 * y.r + m.write.val, y.c + 1⟩ := by unfold mv; rw [hd]; rfl
      rw [e] at hK ⊢
      simp only at hK ⊢
      rw [← ih hy K (by omega), Nat.div_div_eq_div_mul, ← pow_succ']
      congr 2
      omega
    | false =>
      have e : mv m y = ⟨m.state, bit y.r, 2 * y.l + m.write.val, y.r / 2, y.c⟩ := by unfold mv; rw [hd]; rfl
      rw [e] at hK ⊢
      simp only at hK ⊢
      have := m.write.isLt
      rw [← ih hy K hK, show K + (p + 1 - (y.c - s.c)) - (y.c - s.c) = (K + (p - (y.c - s.c)) - (y.c - s.c)) + 1 by omega,
        pow_succ', ← Nat.div_div_eq_div_mul, show (2 * y.l + m.write.val) / 2 = y.l by omega]

/-- `m` copies of `u` in front of `n`, as a number -/
def wpow (u : List Symbol) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | m + 1 => wnum u (wpow u n m)

theorem wnum_pos {u : List Symbol} (h : 1 ∈ u) (n : ℕ) : 0 < wnum u n := by
  induction u with
  | nil => cases h
  | cons x u ih =>
    rcases List.mem_cons.mp h with h | h
    · rw [wnum, ← h]; simp
    · have := ih h; rw [wnum]; omega

theorem wpow_big {u : List Symbol} (h : 1 ∈ u) (n m : ℕ) : 2 ^ m ≤ wpow u n (m + 1) := by
  have hu : 1 ≤ u.length := List.length_pos_of_mem h
  induction m with
  | zero => exact wnum_pos h n
  | succ m ih =>
    calc 2 ^ (m + 1) = 2 ^ 1 * 2 ^ m := by ring
      _ ≤ 2 ^ u.length * wpow u n (m + 1) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hu) ih
      _ ≤ _ := wnum_ge _ _

theorem wpow_mod {u : List Symbol} (hu : 1 ≤ u.length) (n : ℕ) : ∀ m, wpow u n m % 2 ^ m = wpow u n (m + 1) % 2 ^ m := by
  intro m
  induction m with
  | zero => simp [Nat.mod_one]
  | succ m ih => exact window_weaken (by omega) (wnum_mod u _ _ m ih)

theorem shift_reg {q : Fin 5} {K : HT} {v u : List Symbol} {n₀ p : ℕ} {l₀ : HT}
    (h0 : Go tb n₀ ⟨false, 0, ListBlank.mk [], ListBlank.mk []⟩ ⟨false, q, K, app v l₀⟩) (hp : 0 < p)
    (hl : ∀ l, Go tb p ⟨false, q, K, app v l⟩ ⟨false, q, K, app v (app u l)⟩) (h1 : 1 ∈ u) : TabReg tb := by
  have hu : 1 ≤ u.length := List.length_pos_of_mem h1
  obtain ⟨n, rfl⟩ := num_surj l₀
  obtain ⟨k, rfl⟩ := num_surj K
  -- after `m` rounds
  have rounds : ∀ m, Go tb (n₀ + m * p) ⟨false, 0, ListBlank.mk [], ListBlank.mk []⟩
      ⟨false, q, num k, num (wnum v (wpow u n m))⟩ := by
    intro m
    induction m with
    | zero => rw [Nat.zero_mul]; rw [num_app] at h0; exact h0
    | succ m ih =>
      have := ih.trans (by have := hl (num (wpow u n m)); rwa [num_app, num_app, num_app] at this)
      rw [show n₀ + (m + 1) * p = n₀ + m * p + p by ring]
      exact this
  have hM : Matches (stopper tb) tb := fun k m h => by rw [stopper_ongoing, h]
  have reach : ∀ m, ∃ c, nrun tb (n₀ + m * p) nstart = some c ∧ c.q = q ∧ c.a = bit k ∧ c.r = k / 2 ∧
      c.l = wnum v (wpow u n m) := by
    intro m
    have h := rounds m (stopper tb) hM
    have hi : (DC.mk false 0 (ListBlank.mk []) (ListBlank.mk [])).view = Machine.init [] := (view_start 5 ▸ rfl)
    rw [hi] at h
    obtain ⟨c, hc, hv⟩ := nrun_of_run _ _ h
    refine ⟨c, hc, ?_⟩
    simp only [posOf, Position.view, DC.view, Bool.false_eq_true, if_false, Cfg.mk.injEq, Option.some.injEq,
      Tape.mk.injEq] at hv
    obtain ⟨hq, ha, hlft, hr⟩ := hv
    rw [num_tail] at hr
    exact ⟨hq, by rw [ha, num_head], num_inj hr, num_inj hlft⟩
  obtain ⟨s, hs, sq, sa, sr, sl⟩ := reach (p + 1)
  obtain ⟨z, hz, zq, za, zr, zl⟩ := reach (p + 2)
  rw [show n₀ + (p + 2) * p = n₀ + (p + 1) * p + p by ring, nrun_add, hs, Option.bind_some] at hz
  have hc := run_count hz
  -- the head moves to the right in total
  have half : 2 * (z.c - s.c) ≤ p := by
    by_contra hcon
    set Y := wpow u n (p + 1)
    have hY : 2 ^ p ≤ Y := wpow_big h1 n p
    have hY0 : Y ≠ 0 := by have := Nat.pow_pos (n := p) (show 0 < 2 by decide); omega
    set N := Nat.log 2 Y
    have hN1 : 2 ^ N ≤ Y := Nat.pow_log_le_self 2 hY0
    have hN2 : Y < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by decide) Y
    have hNp : p ≤ N := (Nat.le_log_iff_pow_le (by decide) hY0).mpr hY
    have h2 := far_shift p hz (v.length + N) (by omega)
    have h3 : s.l / 2 ^ (v.length + N) = 1 := by
      rw [sl, pow_add, ← Nat.div_div_eq_div_mul, wnum_div]
      exact Nat.div_eq_of_lt_le (by omega) (by rw [pow_succ] at hN2; omega)
    rw [h3] at h2
    have h4 : z.l < 2 ^ (v.length + N) := by
      by_contra h5
      have h6 : 2 ≤ z.l / 2 ^ (v.length + N + (p - (z.c - s.c)) - (z.c - s.c)) := by
        rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), ← pow_succ']
        exact le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (not_lt.mp h5)
      omega
    have h7 : 2 ^ (v.length + N) ≤ z.l := by
      rw [zl, pow_add]
      refine le_trans (Nat.mul_le_mul_left _ (le_trans hN1 ?_)) (wnum_ge _ _)
      change Y ≤ wnum u Y
      exact le_trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))) (wnum_ge _ _)
    omega
  refine loop_tabReg hp hs hz (sq.trans zq.symm) (sa.trans za.symm) (sr.trans zr.symm) (h := z.c - s.c) ?_ le_rfl half
  rw [sl, zl]
  exact window_weaken (by omega) (wnum_mod v _ _ (p + 1) (wpow_mod hu n (p + 1)))

end BB5.Late

/- Skelet 1, `1RB1RD_1LC0RC_1RA1LD_0RE0LB_---1RC`: tape words, base rules, strides.
The words, the rules and the stride and uni-cycle acceleration are from the Coq proof busycoq/verify/Skelet1.v
(github.com/meithecatte/busycoq@bd2e36f6aa204eb011742d2ca6c8741102b2e59e, MIT licence), after Shawn Ligocki's analysis. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

/-- table code -/
def T1 : ℕ := 9541971929099

/-- `tb` contains the table with code `T`; it may have more entries. -/
def Code (tb : Program 5) (T : ℕ) : Prop := ∀ q x m, look T q x = some m → tb.get (q, x) = some m

/-- exactly `n` steps on finite words: `a` ahead, `o` behind -/
def wrun (T : ℕ) : ℕ → Bool → Fin 5 → List Symbol → List Symbol → Option (Bool × Fin 5 × List Symbol × List Symbol)
  | 0, d, q, a, o => some (d, q, a, o)
  | _ + 1, _, _, [], _ => none
  | n + 1, d, q, x :: a, o =>
    match look T q x with
    | none => none
    | some m => bif same d m.left then wrun T n d m.state a (m.write :: o) else wrun T n (!d) m.state o (m.write :: a)

variable {tb : Program 5}

theorem wrun_go {T : ℕ} (hT : Code tb T) (E : Bool → HT) : ∀ (n : ℕ) (d : Bool) (q : Fin 5) (a o : List Symbol)
    {d' : Bool} {q' : Fin 5} {a' o' : List Symbol}, wrun T n d q a o = some (d', q', a', o') →
    Go tb n ⟨d, q, app a (E d), app o (E !d)⟩ ⟨d', q', app a' (E d'), app o' (E !d')⟩ := by
  intro n
  induction n with
  | zero =>
    intro d q a o d' q' a' o' h
    simp only [wrun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    exact Go.refl _
  | succ n ih =>
    intro d q a o d' q' a' o' h
    cases a with
    | nil => simp [wrun] at h
    | cons x a =>
      unfold wrun at h
      cases hl : look T q x with
      | none => rw [hl] at h; cases h
      | some m =>
        have hm := hT q x m hl
        rw [hl] at h
        dsimp only at h
        have one := go_one (tb := tb) (d := d) (q := q) (a := app (x :: a) (E d)) (o := app o (E !d)) (m := m)
          (by simpa [app, ListBlank.append] using hm)
        rw [show n + 1 = 1 + n by omega]
        by_cases hd : m.left = d
        · rw [show same d m.left = true from same_iff.mpr hd, cond_true] at h
          simp only [hd, if_true] at one
          refine Go.trans one ?_
          simpa [app, ListBlank.append] using ih _ _ _ _ h
        · rw [show same d m.left = false from Bool.eq_false_iff.mpr fun h => hd (same_iff.mp h), cond_false] at h
          simp only [hd, if_false] at one
          refine Go.trans one ?_
          have := ih _ _ _ _ h
          rw [Bool.not_not] at this
          simpa [app, ListBlank.append] using this

/- From here on a half tape is a function of the unknown left half tape, so that step counts are uniform in it. -/

abbrev HT := Late.HT → Late.HT

def app (u : List Symbol) (Y : HT) : HT := fun i => Late.app u (Y i)

/-- the blank half tape -/
def bl : HT := fun _ => ListBlank.mk []

/-- One number of steps leads from `c i` to `c' i` for every `i`. -/
def Rc (tb : Program 5) (c c' : Late.HT → DC) : Prop := ∃ n, ∀ i, Go tb n (c i) (c' i)

theorem Rc.refl (c : Late.HT → DC) : Rc tb c c := ⟨0, fun _ => Go.refl _⟩

theorem Rc.trans {c c' c'' : Late.HT → DC} (h : Rc tb c c') (h' : Rc tb c' c'') : Rc tb c c'' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨m, h'⟩ := h'
  exact ⟨n + m, fun i => (h i).trans (h' i)⟩

/-- `cf true l r` is `l <| r`, `cf false l r` is `l |> r` -/
def cf (d : Bool) (l r : HT) : Late.HT → DC :=
  fun i => if d then ⟨true, 2, l i, Late.app [1, 0] (r i)⟩ else ⟨false, 0, r i, l i⟩

def wini (d : Bool) (l r : List Symbol) : Bool × Fin 5 × List Symbol × List Symbol :=
  bif d then (true, 2, l, 1 :: 0 :: r) else (false, 0, r, l)

def wchk (n : ℕ) (d : Bool) (l r : List Symbol) (d' : Bool) (l' r' : List Symbol) : Bool :=
  decide (wrun T1 n (wini d l r).1 (wini d l r).2.1 (wini d l r).2.2.1 (wini d l r).2.2.2 = some (wini d' l' r'))

theorem rule (hT : Code tb T1) (n : ℕ) {d d' : Bool} {l r l' r' : List Symbol} (h : wchk n d l r d' l' r' = true)
    (Y Z : HT) : Rc tb (cf d (app l Y) (app r Z)) (cf d' (app l' Y) (app r' Z)) := by
  have h := of_decide_eq_true h
  refine ⟨n, fun i => ?_⟩
  have g := wrun_go hT (fun b => if b then Y i else Z i) n _ _ _ _ (h.trans (by rfl :
    some (wini d' l' r') = some ((wini d' l' r').1, (wini d' l' r').2.1, (wini d' l' r').2.2.1, (wini d' l' r').2.2.2)))
  cases d <;> cases d' <;> simpa [wini, cf, app, ListBlank.append] using g

/- Words, nearest cell first -/

def rn1 (n : ℕ) : List Symbol := List.replicate n 1 ++ [0]
def xw : List Symbol := rn1 2 ++ rn1 2
def Dl : List Symbol := rn1 1 ++ rn1 2
def Dr : List Symbol := rn1 2 ++ rn1 1
def C0 : List Symbol := rn1 2 ++ rn1 3 ++ rn1 2
def C1 : List Symbol := rn1 1 ++ rn1 0 ++ rn1 2
def C2 : List Symbol := rn1 2 ++ rn1 4
def C3 : List Symbol := rn1 1 ++ rn1 1
def Pw : List Symbol := rn1 2
def F0 : List Symbol := rn1 2 ++ rn1 3 ++ rn1 4
def F1 : List Symbol := rn1 1 ++ rn1 0 ++ rn1 4
def F2 : List Symbol := rn1 2 ++ rn1 6
def F3 : List Symbol := rn1 1 ++ rn1 3
def G0 : List Symbol := rn1 2 ++ rn1 3 ++ rn1 3 ++ rn1 2
def G1 : List Symbol := rn1 1 ++ rn1 0 ++ rn1 3 ++ rn1 2
def G2 : List Symbol := rn1 2 ++ rn1 5 ++ rn1 2

def xs (n : ℕ) (Y : HT) : HT := fun i => rep xw n (Y i)

theorem xs_add (n m : ℕ) (Y : HT) : xs (n + m) Y = xs n (xs m Y) := funext fun _ => rep_add _ _ _ _
theorem xs_succ (n : ℕ) (Y : HT) : xs (n + 1) Y = app xw (xs n Y) := rfl
theorem xs_succ' (n : ℕ) (Y : HT) : xs (n + 1) Y = xs n (app xw Y) := by rw [xs_add]; rfl
theorem xs_one (Y : HT) : xs 1 Y = app xw Y := rfl
theorem xs_zero (Y : HT) : xs 0 Y = Y := rfl
theorem app_app (u v : List Symbol) (Y : HT) : app (u ++ v) Y = app u (app v Y) :=
  funext fun _ => ListBlank.append_assoc _ _ _

section Rules

variable (hT : Code tb T1)
include hT

theorem r_x (Y Z : HT) : Rc tb (cf false Y (app xw Z)) (cf false (app xw Y) Z) :=
  rule hT 10 (d := false) (d' := false) (l := []) (r := xw) (l' := xw) (r' := []) (by decide +kernel) Y Z

theorem r_D (Y Z : HT) : Rc tb (cf false Y (app Dr Z)) (cf false (app Dl Y) Z) :=
  rule hT 7 (d := false) (d' := false) (l := []) (r := Dr) (l' := Dl) (r' := []) (by decide +kernel) Y Z

theorem l_x (Y Z : HT) : Rc tb (cf true (app xw Y) Z) (cf true Y (app xw Z)) :=
  rule hT 6 (d := true) (d' := true) (l := xw) (r := []) (l' := []) (r' := xw) (by decide +kernel) Y Z

theorem l_D (Y Z : HT) : Rc tb (cf true (app Dl Y) Z) (cf true Y (app Dr Z)) :=
  rule hT 9 (d := true) (d' := true) (l := Dl) (r := []) (l' := []) (r' := Dr) (by decide +kernel) Y Z

theorem l_C3 (Y Z : HT) : Rc tb (cf true (app C3 Y) Z) (cf true Y (app C3 Z)) :=
  rule hT 12 (d := true) (d' := true) (l := C3) (r := []) (l' := []) (r' := C3) (by decide +kernel) Y Z

theorem r_xC (Y Z : HT) : Rc tb (cf false (app xw Y) (app C3 Z)) (cf false (app C0 Y) Z) :=
  rule hT 4 (d := false) (d' := false) (l := xw) (r := C3) (l' := C0) (r' := []) (by decide +kernel) Y Z

theorem l_C0 (Y Z : HT) : Rc tb (cf true (app C0 Y) Z) (cf false (app xw (app C1 Y)) Z) := by
  rw [← app_app]
  exact rule hT 17 (d := true) (d' := false) (l := C0) (r := []) (l' := xw ++ C1) (r' := []) (by decide +kernel) Y Z

theorem l_C1 (Y Z : HT) : Rc tb (cf true (app C1 Y) Z) (cf false (app C2 Y) Z) :=
  rule hT 11 (d := true) (d' := false) (l := C1) (r := []) (l' := C2) (r' := []) (by decide +kernel) Y Z

theorem l_C2 (Y Z : HT) : Rc tb (cf true (app C2 Y) Z) (cf false (app xw (app C3 Y)) Z) := by
  rw [← app_app]
  exact rule hT 17 (d := true) (d' := false) (l := C2) (r := []) (l' := xw ++ C3) (r' := []) (by decide +kernel) Y Z

theorem r_xs (n : ℕ) : ∀ Y Z : HT, Rc tb (cf false Y (xs n Z)) (cf false (xs n Y) Z) := by
  induction n with
  | zero => intro Y Z; exact Rc.refl _
  | succ n ih => intro Y Z; rw [xs_succ, xs_succ']; exact (r_x hT _ _).trans (ih _ _)

theorem l_xs (n : ℕ) : ∀ Y Z : HT, Rc tb (cf true (xs n Y) Z) (cf true Y (xs n Z)) := by
  induction n with
  | zero => intro Y Z; exact Rc.refl _
  | succ n ih => intro Y Z; rw [xs_succ, xs_succ']; exact (l_x hT _ _).trans (ih _ _)

end Rules

/-- One stride: the head crosses the right half tape and comes back, `Y` has become `Y'`. -/
def Str (tb : Program 5) (Y Y' : HT) : Prop := ∀ l, Rc tb (cf false l Y) (cf true l Y')

theorem Str.xs (hT : Code tb T1) {Y Y' : HT} (h : Str tb Y Y') (n : ℕ) : Str tb (xs n Y) (xs n Y') := fun l =>
  ((r_xs hT n l Y).trans (h _)).trans (l_xs hT n l Y')

theorem Str.D (hT : Code tb T1) {Y Y' : HT} (h : Str tb Y Y') : Str tb (app Dr Y) (app Dr Y') := fun l =>
  ((r_D hT l Y).trans (h _)).trans (l_D hT l Y')

/-- the counter word: four strides behind it make one in front of it -/
theorem Str.C (hT : Code tb T1) {V0 V1 V2 V3 V4 : HT} (h0 : Str tb V0 V1) (h1 : Str tb V1 V2) (h2 : Str tb V2 V3)
    (h3 : Str tb V3 V4) : Str tb (app xw (app C3 V0)) (app C3 (Sk1.xs 2 V4)) := fun l =>
  (r_x hT l _).trans <| (r_xC hT l V0).trans <| (h0 _).trans <| (l_C0 hT l V1).trans <| (h1 _).trans <|
  (l_x hT _ V2).trans <| (l_C1 hT l _).trans <| (r_x hT _ V2).trans <| (h2 _).trans <| (l_x hT _ V3).trans <|
  (l_C2 hT l _).trans <| (r_x hT _ V3).trans <| (h3 _).trans <| (l_x hT _ V4).trans <| (l_x hT _ _).trans <|
  l_C3 hT l _

/- The repeated block of the right tape, and its images on the left -/

def Gr5 (a b c d e : ℕ) (Y : HT) : HT :=
  xs a (app Dr (xs b (app Dr (xs c (app Dr (xs d (app Dr (xs e (app Dr Y)))))))))

def Gr (Y : HT) : HT := Gr5 300 30826 72142 3076 1538 Y

theorem Str.G5 (hT : Code tb T1) (a b c d e : ℕ) {Y Y' : HT} (h : Str tb Y Y') :
    Str tb (Gr5 a b c d e Y) (Gr5 a b c d e Y') :=
  ((((((((((h.D hT).xs hT _).D hT).xs hT _).D hT).xs hT _).D hT).xs hT _).D hT).xs hT _)

theorem Str.G (hT : Code tb T1) {Y Y' : HT} (h : Str tb Y Y') : Str tb (Gr Y) (Gr Y') := by
  unfold Gr
  exact h.G5 hT 300 30826 72142 3076 1538

theorem Str.Gs (hT : Code tb T1) (c : ℕ) : ∀ {Y Y' : HT}, Str tb Y Y' → Str tb (Gr^[c] Y) (Gr^[c] Y') := by
  induction c with
  | zero => intro Y Y' h; exact h
  | succ c ih =>
    intro Y Y' h
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (h.G hT)

/- ### Right half tapes with pending strides -/

inductive RT
  | nil
  | x (c : ℕ) (t : RT)
  | X (c : ℕ) (t : RT)
  | D (t : RT)
  | C (t : RT)
  | P (t : RT)
  | G (c : ℕ) (t : RT)
  | pend (m k : ℕ) (t : RT)
  | hole (m k : ℕ)

/-- `V` is the unknown count in `X`, `ρ i` the unknown tail after `i` strides. -/
structure Env where
  V : ℕ
  l : HT
  ρ : ℕ → HT

/-- The half tape `t` behind `s` words `x`, after `i` strides. A counter `C` passes `4 i` strides on, and every stride
leaves two more words `x` behind it, in front of the next run. -/
def den (e : Env) : RT → ℕ → ℕ → HT
  | .nil, s, _ => xs s bl
  | .x c t, s, i => den e t (s + c) i
  | .X c t, s, i => den e t (s + c + e.V) i
  | .D t, s, i => xs s (app Dr (den e t 0 i))
  | .C t, s, i => xs (s - i) (app C3 (den e t (2 * i) (4 * i)))
  | .P t, s, i => xs s (app Pw (den e t 0 i))
  | .G c t, s, i => xs s (Gr^[c] (den e t 0 i))
  | .pend m _ t, s, i => if i = 0 then xs s (den e t 0 m) else den e t s (m + i)
  | .hole m _, s, i => xs s (e.ρ (m + i))

def Chain (tb : Program 5) (ρ : ℕ → HT) (k : ℕ) : Prop := ∀ i < k, Str tb (ρ i) (ρ (i + 1))

/-- `i` strides are possible. -/
def ok (tb : Program 5) (e : Env) : RT → ℕ → ℕ → Prop
  | .nil, _, i => i = 0
  | .x c t, s, i => ok tb e t (s + c) i
  | .X c t, s, i => ok tb e t (s + c) i
  | .D t, _, i => ok tb e t 0 i
  | .C t, s, i => i ≤ s ∧ (i = 0 ∨ ok tb e t (2 * (i - 1)) (4 * i))
  | .P t, _, i => i = 0 ∨ t = .nil
  | .G _ t, _, i => ok tb e t 0 i
  | .pend m _ t, s, i => ok tb e t 0 m ∧ (i = 0 ∨ ok tb e t s (m + i))
  | .hole m k, _, i => m + i ≤ k ∧ Chain tb e.ρ k

theorem ok_mono {e : Env} {t : RT} : ∀ {s s' i j : ℕ}, ok tb e t s i → j ≤ i → s + j ≤ s' + i → ok tb e t s' j := by
  induction t with
  | nil => intro s s' i j h hj _; exact Nat.le_zero.mp (h ▸ hj)
  | x c t ih => intro s s' i j h hj hs; exact ih h hj (by omega)
  | X c t ih => intro s s' i j h hj hs; exact ih h hj (by omega)
  | D t ih => intro s s' i j h hj _; exact ih h hj (by omega)
  | C t ih =>
    intro s s' i j h hj hs
    refine ⟨by have := h.1; omega, ?_⟩
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · exact Or.inl h0
    · rcases h.2 with h2 | h2
      · omega
      · exact Or.inr (ih h2 (by omega) (by omega))
  | P t ih => intro s s' i j h hj _; exact h.imp (fun h => by omega) id
  | G c t ih => intro s s' i j h hj _; exact ih h hj (by omega)
  | pend m k t ih =>
    intro s s' i j h hj hs
    refine ⟨h.1, ?_⟩
    rcases h.2 with h2 | h2
    · exact Or.inl (by omega)
    · exact Or.inr (ih h2 (by omega) (by omega))
  | hole m k => intro s s' i j h hj _; exact ⟨by have := h.1; omega, h.2⟩

theorem xs_comm (r s : ℕ) (Y : HT) : xs (r + s) Y = xs s (xs r Y) := by rw [Nat.add_comm, xs_add]

/-- More words `x` in front do not change possible strides. -/
theorem den_shift {e : Env} {t : RT} : ∀ {r s i : ℕ}, ok tb e t r i → den e t (r + s) i = xs s (den e t r i) := by
  induction t with
  | nil => intro r s i _; exact xs_comm _ _ _
  | x c t ih => intro r s i h; simp only [den]; rw [Nat.add_right_comm]; exact ih h
  | X c t ih =>
    intro r s i h
    simp only [den]
    rw [show r + s + c + e.V = r + c + e.V + s by omega]
    exact ih (ok_mono h le_rfl (by omega))
  | D t ih => intro r s i _; exact xs_comm _ _ _
  | C t ih =>
    intro r s i h
    simp only [den]
    rw [show r + s - i = r - i + s by have := h.1; omega]
    exact xs_comm _ _ _
  | P t ih => intro r s i _; exact xs_comm _ _ _
  | G c t ih => intro r s i _; exact xs_comm _ _ _
  | pend m k t ih =>
    intro r s i h
    simp only [den]
    by_cases h0 : i = 0
    · rw [if_pos h0, if_pos h0]; exact xs_comm _ _ _
    · rw [if_neg h0, if_neg h0]; exact ih (h.2.resolve_left h0)
  | hole m k => intro r s i _; exact xs_comm _ _ _

theorem r_PR (hT : Code tb T1) : Str tb (app Pw bl) (app Pw bl) := by
  intro l
  have h := rule hT 9 (d := false) (d' := true) (l := []) (r := Pw ++ [0, 0]) (l' := []) (r' := Pw) (by decide +kernel)
    l bl
  have e : app [0, 0] bl = bl := by
    funext i
    have := rep_blank 2 1
    simpa [rep, bits, app, bl] using this
  rw [app_app, e] at h
  exact h

theorem stride (hT : Code tb T1) {e : Env} {t : RT} : ∀ {s i : ℕ}, ok tb e t s (i + 1) →
    Str tb (den e t s i) (den e t s (i + 1)) := by
  induction t with
  | nil => intro s i h; simp [ok] at h
  | x c t ih => intro s i h; exact ih h
  | X c t ih => intro s i h; exact ih (ok_mono h le_rfl (by omega))
  | D t ih => intro s i h; exact ((ih h).D hT).xs hT s
  | C t ih =>
    intro s i h
    obtain ⟨h1, h2⟩ := h
    have h2 : ok tb e t (2 * i) (4 * i + 4) := by
      have := h2.resolve_left (by omega)
      rwa [show 2 * (i + 1 - 1) = 2 * i by omega, show 4 * (i + 1) = 4 * i + 4 by ring] at this
    have st : ∀ j < 4, Str tb (den e t (2 * i) (4 * i + j)) (den e t (2 * i) (4 * i + (j + 1))) :=
      fun j hj => ih (ok_mono h2 (by omega) (by omega))
    have := ((Str.C hT (st 0 (by omega)) (st 1 (by omega)) (st 2 (by omega)) (st 3 (by omega))).xs hT (s - (i + 1)))
    simp only [den]
    rw [show s - i = s - (i + 1) + 1 by omega, xs_succ', show 2 * (i + 1) = 2 * i + 2 by ring,
      show 4 * (i + 1) = 4 * i + 4 by ring, den_shift h2]
    exact this
  | P t ih =>
    intro s i h
    rcases h with h | rfl
    · omega
    · exact (r_PR hT).xs hT s
  | G c t ih => intro s i h; exact ((ih h).Gs hT c).xs hT s
  | pend m k t ih =>
    intro s i h
    have h2 := h.2.resolve_left (by omega)
    simp only [den]
    rw [if_neg (show i + 1 ≠ 0 by omega)]
    by_cases h0 : i = 0
    · subst h0
      have := ih (i := m) h2
      rw [if_pos rfl, ← den_shift h.1, Nat.zero_add]
      exact this
    · rw [if_neg h0]
      exact ih (i := m + i) h2
  | hole m k => intro s i h; exact (h.2 _ (by have := h.1; omega)).xs hT s

/-- pending strides are possible -/
def wf (tb : Program 5) (e : Env) : RT → Prop
  | .nil => True
  | .x _ t => wf tb e t
  | .X _ t => wf tb e t
  | .D t => wf tb e t
  | .C t => wf tb e t
  | .P t => wf tb e t
  | .G _ t => wf tb e t
  | .pend m k t => m ≤ k ∧ ok tb e t 0 k ∧ wf tb e t
  | .hole m k => m ≤ k ∧ Chain tb e.ρ k

theorem den_zero {e : Env} {t : RT} : ∀ {s : ℕ}, den e t s 0 = xs s (den e t 0 0) := by
  induction t with
  | nil => intro s; rfl
  | x c t ih => intro s; simp only [den]; rw [ih, ih (s := 0 + c), Nat.zero_add, xs_add]
  | X c t ih => intro s; simp only [den]; rw [ih, ih (s := 0 + c + e.V), Nat.zero_add, Nat.add_assoc, xs_add]
  | D t ih => intro s; rfl
  | C t ih => intro s; rfl
  | P t ih => intro s; rfl
  | G c t ih => intro s; rfl
  | pend m k t ih => intro s; simp only [den, if_true]; rfl
  | hole m k => intro s; rfl

theorem den_pend {e : Env} {m k : ℕ} {t : RT} : den e (.pend m k t) 0 0 = den e t 0 m := by
  simp only [den, if_true]; rfl

end BB5.Sk1

/- Skelet 1: strides on the right half tape with pending strides. Written with recursors, for the kernel. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

variable {tb : Program 5}

def omap (f : RT → RT) (r : Option RT) : Option RT := match r with | none => none | some t => some (f t)

theorem omap_some {f : RT → RT} {r : Option RT} {t : RT} (h : omap f r = some t) : ∃ t', r = some t' ∧ t = f t' := by
  cases r with
  | none => cases h
  | some t' => exact ⟨t', rfl, (Option.some.inj h).symm⟩

def mkx (n : ℕ) (t : RT) : RT := Nat.rec t (fun m _ => .x (Nat.succ m) t) n

/-- `n` words `x` in front, plus the unknown ones if `f` -/
def out (f : Bool) (n : ℕ) (t : RT) : RT := bif f then frc n fun n => .X n t else mkx n t

def isNil : RT → Bool
  | .nil => true
  | _ => false

theorem isNil_eq {t : RT} (h : isNil t = true) : t = .nil := by cases t <;> simp_all [isNil]

def mn (a b : ℕ) : ℕ := frc b fun b => bif Nat.ble a b then a else b

theorem mn_le (a b : ℕ) : mn a b ≤ a ∧ mn a b ≤ b := by
  rw [mn, frc_eq]
  cases h : Nat.ble a b
  · rw [cond_false]
    have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq.mpr h'] at h; cases h
    omega
  · rw [cond_true]
    exact ⟨le_rfl, Nat.ble_eq.mp h⟩

def huge : ℕ := 10 ^ 120

/-- number of possible strides; `g`: the strides come from a counter, `n` strides bring `n / 2 - 2` words `x` with them -/
noncomputable def cap (t : RT) : ℕ → Bool → ℕ :=
  RT.rec (motive := fun _ => ℕ → Bool → ℕ) (fun _ _ => 0) (fun c _ ih s g => ih (Nat.add s c) g)
    (fun c _ ih s g => ih (Nat.add s c) g) (fun _ ih _ _ => ih 0 false)
    (fun _ ih s g => mn (bif g then Nat.sub (Nat.mul 2 s) 4 else s) (Nat.div (ih 0 true) 4))
    (fun t _ _ _ => bif isNil t then huge else 0) (fun _ _ ih _ _ => ih 0 false) (fun m k _ _ _ _ => Nat.sub k m)
    (fun m k _ _ => Nat.sub k m) t

theorem cap_ok {e : Env} {t : RT} : ∀ {s : ℕ} {g : Bool}, wf tb e t → ∀ n ≤ cap t s g,
    ok tb e t (s + (bif g then n / 2 - 2 else 0)) n := by
  induction t with
  | nil => intro s g _ n h; exact Nat.le_zero.mp h
  | x c t ih =>
    intro s g hw n h
    have := ih (s := s + c) (g := g) hw n h
    change ok tb e t (s + _ + c) n
    rwa [Nat.add_right_comm] at this
  | X c t ih =>
    intro s g hw n h
    have := ih (s := s + c) (g := g) hw n h
    change ok tb e t (s + _ + c) n
    rwa [Nat.add_right_comm] at this
  | D t ih => intro s g hw n h; exact ih (s := 0) (g := false) hw n h
  | C t ih =>
    intro s g hw n h
    have h1 := mn_le (bif g then Nat.sub (Nat.mul 2 s) 4 else s) (Nat.div (cap t 0 true) 4)
    have h2 : n ≤ cap t 0 true / 4 := le_trans h h1.2
    have h3 : n ≤ (bif g then Nat.sub (Nat.mul 2 s) 4 else s) := le_trans h h1.1
    refine ⟨?_, ?_⟩
    · cases g
      · exact h3
      · have h3 : n ≤ 2 * s - 4 := h3
        change n ≤ s + (n / 2 - 2)
        omega
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Or.inl h0
      · right
        have := ih (s := 0) (g := true) hw (4 * n) (by omega)
        rwa [cond_true, show 0 + (4 * n / 2 - 2) = 2 * (n - 1) by omega] at this
  | P t ih =>
    intro s g _ n h
    change n ≤ (bif isNil t then huge else 0) at h
    cases hp : isNil t
    · rw [hp] at h; exact Or.inl (Nat.le_zero.mp h)
    · exact Or.inr (isNil_eq hp)
  | G c t ih => intro s g hw n h; exact ih (s := 0) (g := false) hw n h
  | pend m k t ih =>
    intro s g hw n h
    have h : n ≤ k - m := h
    have := hw.1
    exact ⟨ok_mono hw.2.1 hw.1 (by omega), Or.inr (ok_mono hw.2.1 (by omega) (by omega))⟩
  | hole m k => intro s g hw n h; have h : n ≤ k - m := h; exact ⟨by have := hw.1; omega, hw.2⟩

theorem cap_ok0 {e : Env} {t : RT} {n : ℕ} (hw : wf tb e t) (h : n ≤ cap t 0 false) : ok tb e t 0 n :=
  cap_ok (s := 0) (g := false) hw n h

def isPend : RT → Bool
  | .pend _ _ _ => true
  | _ => false

/-- the cut: strides behind this point stay pending -/
noncomputable def cutD (t : RT) (s n a : ℕ) (f : Bool) : Option RT :=
  frc (cap t 0 false) fun k => bif Nat.ble n k then frc n fun n => some (out f (Nat.add s a) (.D (.pend n k t))) else none

/-- `n` strides on `x^s t`, with `a` more words `x` in front of the result; `b` items are handled before the cut. -/
noncomputable def str (t : RT) : ℕ → ℕ → ℕ → ℕ → Bool → Option RT :=
  RT.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool → Option RT)
    (fun _ _ _ _ _ => none)
    (fun c _ ih b s n a f => ih b (Nat.add s c) n a f)
    (fun c _ ih b s n a f => bif f then none else ih b (Nat.add s c) n a true)
    (fun t ih b s n a f => bif isPend t then omap (fun t' => out f (Nat.add s a) (.D t')) (ih b 0 n 0 false) else
      Nat.rec (cutD t s n a f) (fun b _ => omap (fun t' => out f (Nat.add s a) (.D t')) (ih b 0 n 0 false)) b)
    (fun _ ih b s n a f => bif Nat.ble n s then
      omap (fun t' => out f (Nat.add (Nat.sub s n) a) (.C t'))
        (Nat.rec (ih b 0 0 0 false) (fun j _ => ih b (Nat.mul 2 j) (Nat.mul 4 (Nat.succ j)) 2 false) n) else none)
    (fun t _ _ s _ a f => bif isNil t then some (out f (Nat.add s a) (.P .nil)) else none)
    (fun c _ ih b s n a f => omap (fun t' => out f (Nat.add s a) (.G c t')) (ih b 0 n 0 false))
    (fun m k t ih b s n a f => bif Nat.beq s 0 && !f then
      frc (Nat.add m n) fun m => bif Nat.ble m k then some (out f (Nat.add s a) (.pend m k t)) else none
      else ih b s (Nat.add m n) a f)
    (fun m k _ s n a f => frc (Nat.add m n) fun m => bif Nat.ble m k then some (out f (Nat.add s a) (.hole m k)) else none)
    t

section Sound

variable {e : Env}

/-- the unknown part of the front run -/
def vv (e : Env) (f : Bool) : ℕ := bif f then e.V else 0

theorem den_mkx (n : ℕ) (t : RT) : den e (mkx n t) 0 0 = xs n (den e t 0 0) := by
  cases n with
  | zero => rfl
  | succ n => change den e t (0 + (n + 1)) 0 = _; rw [den_zero, Nat.zero_add]

theorem wf_mkx {n : ℕ} {t : RT} : wf tb e (mkx n t) ↔ wf tb e t := by cases n <;> exact Iff.rfl

theorem den_out (f : Bool) (n : ℕ) (t : RT) : den e (out f n t) 0 0 = xs (n + vv e f) (den e t 0 0) := by
  cases f
  · exact den_mkx n t
  · unfold out
    rw [cond_true, frc_eq]
    change den e t (0 + n + e.V) 0 = _
    rw [den_zero, Nat.zero_add]; rfl

theorem wf_out {f : Bool} {n : ℕ} {t : RT} : wf tb e (out f n t) ↔ wf tb e t := by
  cases f
  · exact wf_mkx
  · unfold out; rw [cond_true, frc_eq]; exact Iff.rfl

theorem den_D' (t : RT) : den e (.D t) 0 0 = app Dr (den e t 0 0) := rfl

theorem str_ok {t : RT} : ∀ {b s n a : ℕ} {f : Bool} {t' : RT}, wf tb e t → str t b s n a f = some t' →
    wf tb e t' ∧ ok tb e t s n ∧ den e t' 0 0 = xs a (den e t (s + vv e f) n) := by
  induction t with
  | nil => intro b s n a f t' _ h; cases h
  | x c t ih =>
    intro b s n a f t' hw h
    have := ih (b := b) (s := s + c) (n := n) (a := a) (f := f) hw h
    refine ⟨this.1, this.2.1, this.2.2.trans ?_⟩
    simp only [den, Nat.add_right_comm]
  | X c t ih =>
    intro b s n a f t' hw h
    cases f
    · have := ih (b := b) (s := s + c) (n := n) (a := a) (f := true) hw h
      exact ⟨this.1, this.2.1, this.2.2⟩
    · cases h
  | D t ih =>
    intro b s n a f t' hw h
    have deep : ∀ b, omap (fun t' => out f (Nat.add s a) (.D t')) (str t b 0 n 0 false) = some t' →
        wf tb e t' ∧ ok tb e (.D t) s n ∧ den e t' 0 0 = xs a (den e (.D t) (s + vv e f) n) := by
      intro b h
      obtain ⟨t1, h1, rfl⟩ := omap_some h
      have := ih (b := b) (s := 0) (n := n) (a := 0) (f := false) hw h1
      refine ⟨wf_out.mpr this.1, this.2.1, ?_⟩
      rw [den_out]
      change xs (s + a + vv e f) (app Dr (den e t1 0 0)) = xs a (xs (s + vv e f) (app Dr (den e t 0 n)))
      rw [this.2.2, ← xs_add]
      change xs (s + a + vv e f) (app Dr (den e t 0 n)) = _
      congr 1; omega
    change (bif isPend t then omap (fun t' => out f (Nat.add s a) (.D t')) (str t b 0 n 0 false) else
      Nat.rec (cutD t s n a f) (fun b _ => omap (fun t' => out f (Nat.add s a) (.D t')) (str t b 0 n 0 false)) b) = some t' at h
    cases hp : isPend t
    swap
    · rw [hp, cond_true] at h
      exact deep b h
    rw [hp, cond_false] at h
    cases b with
    | zero =>
      change cutD t s n a f = some t' at h
      unfold cutD at h
      simp only [frc_eq] at h
      cases hc : Nat.ble n (cap t 0 false)
      · rw [hc] at h; cases h
      · rw [hc, cond_true] at h
        obtain rfl := Option.some.inj h
        have hn := Nat.ble_eq.mp hc
        have hk := cap_ok0 (tb := tb) (e := e) (t := t) hw le_rfl
        refine ⟨wf_out.mpr ⟨hn, hk, hw⟩, (show ok tb e t 0 n from ok_mono hk hn (by omega)), ?_⟩
        rw [den_out]
        rw [den_D', den_pend]
        change xs (s + a + vv e f) (app Dr (den e t 0 n)) = xs a (xs (s + vv e f) (app Dr (den e t 0 n)))
        rw [← xs_add]
        congr 1; omega
    | succ b => exact deep b h
  | C t ih =>
    intro b s n a f t' hw h
    change (bif Nat.ble n s then omap (fun t' => out f (Nat.add (Nat.sub s n) a) (.C t'))
      (Nat.rec (str t b 0 0 0 false) (fun j _ => str t b (Nat.mul 2 j) (Nat.mul 4 (Nat.succ j)) 2 false) n)
      else none) = some t' at h
    cases hc : Nat.ble n s
    · rw [hc] at h; cases h
    · rw [hc, cond_true] at h
      have hn := Nat.ble_eq.mp hc
      obtain ⟨t1, h1, rfl⟩ := omap_some h
      have key : wf tb e t1 ∧ (n = 0 ∨ ok tb e t (2 * (n - 1)) (4 * n)) ∧ den e t1 0 0 = den e t (2 * n) (4 * n) := by
        cases n with
        | zero =>
          have := ih (b := b) (s := 0) (n := 0) (a := 0) (f := false) hw h1
          exact ⟨this.1, Or.inl rfl, this.2.2⟩
        | succ j =>
          have := ih (b := b) (s := 2 * j) (n := 4 * (j + 1)) (a := 2) (f := false) hw h1
          refine ⟨this.1, Or.inr this.2.1, this.2.2.trans ?_⟩
          exact (den_shift this.2.1).symm
      refine ⟨wf_out.mpr key.1, ⟨hn, key.2.1⟩, ?_⟩
      rw [den_out]
      change xs (s - n + a + vv e f) (app C3 (den e t1 0 0)) =
        xs a (xs (s + vv e f - n) (app C3 (den e t (2 * n) (4 * n))))
      rw [key.2.2, ← xs_add]
      congr 1; omega
  | P t ih =>
    intro b s n a f t' hw h
    change (bif isNil t then some (out f (Nat.add s a) (.P .nil)) else none) = some t' at h
    cases hc : isNil t
    · rw [hc] at h; cases h
    · rw [hc, cond_true] at h
      obtain rfl := isNil_eq hc
      obtain rfl := Option.some.inj h
      refine ⟨wf_out.mpr trivial, Or.inr rfl, ?_⟩
      rw [den_out]
      change xs (s + a + vv e f) _ = xs a (xs (s + vv e f) _)
      rw [← xs_add]
      congr 1; omega
  | G c t ih =>
    intro b s n a f t' hw h
    obtain ⟨t1, h1, rfl⟩ := omap_some h
    have := ih (b := b) (s := 0) (n := n) (a := 0) (f := false) hw h1
    refine ⟨wf_out.mpr this.1, this.2.1, ?_⟩
    rw [den_out]
    change xs (s + a + vv e f) (Gr^[c] (den e t1 0 0)) = xs a (xs (s + vv e f) (Gr^[c] (den e t 0 n)))
    rw [this.2.2, ← xs_add]
    change xs (s + a + vv e f) (Gr^[c] (den e t 0 n)) = _
    congr 1; omega
  | pend m k t ih =>
    intro b s n a f t' hw h
    have hm : ok tb e t 0 m := ok_mono hw.2.1 hw.1 (by have := hw.1; omega)
    change (bif Nat.beq s 0 && !f then
      frc (Nat.add m n) fun m => bif Nat.ble m k then some (out f (Nat.add s a) (.pend m k t)) else none
      else str t b s (Nat.add m n) a f) = some t' at h
    cases hc : (Nat.beq s 0 && !f)
    · rw [hc, cond_false] at h
      have := ih (b := b) (s := s) (n := m + n) (a := a) (f := f) hw.2.2 h
      refine ⟨this.1, ⟨hm, Or.inr this.2.1⟩, this.2.2.trans ?_⟩
      simp only [den]
      by_cases h0 : n = 0
      · rw [if_pos h0, h0, ← den_shift hm, Nat.zero_add]; rfl
      · rw [if_neg h0]
    · rw [hc, cond_true, frc_eq] at h
      rw [Bool.and_eq_true, beq_iff] at hc
      obtain ⟨rfl, hf⟩ := hc
      obtain rfl : f = false := by simpa using hf
      cases hk : Nat.ble (Nat.add m n) k
      · rw [hk] at h; cases h
      · rw [hk, cond_true] at h
        obtain rfl := Option.some.inj h
        have hn : m + n ≤ k := Nat.ble_eq.mp hk
        refine ⟨wf_out.mpr ⟨hn, hw.2⟩, ⟨hm, Or.inr (ok_mono hw.2.1 hn (by omega))⟩, ?_⟩
        rw [den_out, den_pend]
        change xs (0 + a + 0) (den e t 0 (m + n)) = _
        rw [Nat.zero_add, Nat.add_zero]
        simp only [den]
        by_cases h0 : n = 0
        · rw [if_pos h0, h0]; rfl
        · rw [if_neg h0]; rfl
  | hole m k =>
    intro b s n a f t' hw h
    change (frc (Nat.add m n) fun m => bif Nat.ble m k then some (out f (Nat.add s a) (.hole m k)) else none) = some t' at h
    rw [frc_eq] at h
    cases hc : Nat.ble (Nat.add m n) k
    · rw [hc] at h; cases h
    · rw [hc, cond_true] at h
      obtain rfl := Option.some.inj h
      have hn : m + n ≤ k := Nat.ble_eq.mp hc
      refine ⟨wf_out.mpr ⟨hn, hw.2⟩, ⟨hn, hw.2⟩, ?_⟩
      rw [den_out]
      change xs (s + a + vv e f) (e.ρ (m + n + 0)) = xs a (xs (s + vv e f) (e.ρ (m + n)))
      rw [← xs_add]
      congr 1; omega

/-- strides without extra words in front -/
theorem str_ok0 {t : RT} {b n a : ℕ} {t' : RT} (hw : wf tb e t) (h : str t b 0 n a false = some t') :
    wf tb e t' ∧ ok tb e t 0 n ∧ den e t' 0 0 = xs a (den e t 0 n) := str_ok hw h

/- Access to the front of the right half tape -/

/-- number of items handled before a cut -/
def B : ℕ := 2

/-- carry out pending strides at the front -/
noncomputable def una (R : RT) : RT :=
  match R with
  | .pend m _ t => (match str t B 0 m 0 false with | some t' => t' | none => R)
  | _ => R

theorem una_ok {R : RT} (hw : wf tb e R) : wf tb e (una R) ∧ den e (una R) 0 0 = den e R 0 0 := by
  cases R with
  | pend m k t =>
    unfold una
    dsimp only
    split
    · rename_i t' h
      have := str_ok0 hw.2.2 h
      exact ⟨this.1, by rw [den_pend]; exact this.2.2⟩
    · exact ⟨hw, rfl⟩
  | _ => exact ⟨hw, rfl⟩

noncomputable def pushx (c : ℕ) (R : RT) : RT :=
  match R with
  | .x c' t => frc (Nat.add c c') fun c => .x c t
  | .X c' t => frc (Nat.add c c') fun c => .X c t
  | .pend m _ t => (match str t B 0 m c false with | some t' => t' | none => .x c R)
  | _ => .x c R

theorem pushx_ok {c : ℕ} {R : RT} (hw : wf tb e R) :
    wf tb e (pushx c R) ∧ den e (pushx c R) 0 0 = xs c (den e R 0 0) := by
  have std : wf tb e (.x c R) ∧ den e (.x c R) 0 0 = xs c (den e R 0 0) :=
    ⟨hw, by change den e R (0 + c) 0 = _; rw [den_zero, Nat.zero_add]⟩
  cases R with
  | x c' t =>
    unfold pushx
    simp only [frc_eq]
    refine ⟨hw, ?_⟩
    change den e t (0 + (c + c')) 0 = xs c (den e t (0 + c') 0)
    rw [den_zero, den_zero (s := 0 + c'), ← xs_add]; congr 1; omega
  | X c' t =>
    unfold pushx
    simp only [frc_eq]
    refine ⟨hw, ?_⟩
    change den e t (0 + (c + c') + e.V) 0 = xs c (den e t (0 + c' + e.V) 0)
    rw [den_zero, den_zero (s := 0 + c' + e.V), ← xs_add]; congr 1; omega
  | pend m k t =>
    unfold pushx
    dsimp only
    split
    · rename_i t' h
      have := str_ok0 hw.2.2 h
      exact ⟨this.1, by rw [den_pend]; exact this.2.2⟩
    · exact std
  | _ => exact std

noncomputable def pushX (c : ℕ) (R : RT) : RT :=
  match una R with
  | .x c' t => frc (Nat.add c c') fun c => .X c t
  | _ => .X c (una R)

theorem pushX_ok {c : ℕ} {R : RT} (hw : wf tb e R) :
    wf tb e (pushX c R) ∧ den e (pushX c R) 0 0 = xs (c + e.V) (den e R 0 0) := by
  obtain ⟨h1, h2⟩ := una_ok hw
  rw [← h2]
  unfold pushX
  split
  · rename_i c' t h
    rw [h] at h1 ⊢
    rw [frc_eq]
    refine ⟨h1, ?_⟩
    change den e t (0 + (c + c') + e.V) 0 = xs (c + e.V) (den e t (0 + c') 0)
    rw [den_zero, den_zero (s := 0 + c'), ← xs_add]; congr 1; omega
  · refine ⟨h1, ?_⟩
    change den e (una R) (0 + c + e.V) 0 = _
    rw [den_zero, Nat.zero_add]

theorem den_G (c : ℕ) (t : RT) : den e (.G c t) 0 0 = Gr^[c] (den e t 0 0) := by
  simp only [den]
  exact xs_zero _

noncomputable def pushG (c : ℕ) (R : RT) : RT :=
  match una R with
  | .G c' t => frc (Nat.add c c') fun c => .G c t
  | _ => .G c (una R)

theorem pushG_ok {c : ℕ} {R : RT} (hw : wf tb e R) :
    wf tb e (pushG c R) ∧ den e (pushG c R) 0 0 = Gr^[c] (den e R 0 0) := by
  obtain ⟨h1, h2⟩ := una_ok hw
  rw [← h2]
  unfold pushG
  split
  · rename_i c' t h
    rw [h] at h1 ⊢
    rw [frc_eq]
    refine ⟨h1, ?_⟩
    rw [den_G, den_G]
    exact Function.iterate_add_apply Gr c c' (den e t 0 0)
  · exact ⟨h1, den_G _ _⟩

def mkG (n : ℕ) (t : RT) : RT := Nat.rec t (fun j _ => .G (Nat.succ j) t) n

def gx (a b c d f : ℕ) (t : RT) : RT := .x a (.D (.x b (.D (.x c (.D (.x d (.D (.x f (.D t)))))))))

/-- take one word `x` from the front -/
noncomputable def unx (R : RT) : Option RT :=
  match una R with
  | .x c t => Nat.rec none (fun m _ => some (mkx m t)) c
  | .X c t => Nat.rec none (fun m _ => some (.X m t)) c
  | .G c t => Nat.rec none (fun m _ => some (gx 299 30826 72142 3076 1538 (mkG m t))) c
  | _ => none

theorem den_x (n : ℕ) (t : RT) : den e (.x n t) 0 0 = xs n (den e t 0 0) := by
  change den e t (0 + n) 0 = _; rw [den_zero, Nat.zero_add]

theorem den_D (t : RT) : den e (.D t) 0 0 = app Dr (den e t 0 0) := rfl

theorem den_gx (a b c d f : ℕ) (t : RT) : app xw (den e (gx a b c d f t) 0 0) = Gr5 (a + 1) b c d f (den e t 0 0) := by
  unfold gx
  simp only [den_x, den_D]
  rfl

theorem wf_gx (a b c d f : ℕ) (t : RT) : wf tb e (gx a b c d f t) ↔ wf tb e t := Iff.rfl

theorem den_mkG (n : ℕ) (t : RT) : den e (mkG n t) 0 0 = Gr^[n] (den e t 0 0) := by
  cases n with
  | zero => rfl
  | succ n => exact den_G _ _

theorem wf_mkG (n : ℕ) (t : RT) : wf tb e (mkG n t) ↔ wf tb e t := by cases n <;> exact Iff.rfl

theorem unx_ok {R R' : RT} (hw : wf tb e R) (h : unx R = some R') :
    wf tb e R' ∧ den e R 0 0 = app xw (den e R' 0 0) := by
  obtain ⟨h1, h2⟩ := una_ok hw
  rw [← h2]
  unfold unx at h
  split at h
  · rename_i c t hu
    rw [hu] at h1 ⊢
    cases c with
    | zero => cases h
    | succ m =>
      obtain rfl := Option.some.inj h
      exact ⟨wf_mkx.mpr h1, by rw [den_mkx, den_x, xs_succ]⟩
  · rename_i c t hu
    rw [hu] at h1 ⊢
    cases c with
    | zero => cases h
    | succ m =>
      obtain rfl := Option.some.inj h
      refine ⟨h1, ?_⟩
      change den e t (0 + (m + 1) + e.V) 0 = app xw (den e t (0 + m + e.V) 0)
      rw [den_zero, den_zero (s := 0 + m + e.V), ← xs_succ]; congr 1; omega
  · rename_i c t hu
    rw [hu] at h1 ⊢
    cases c with
    | zero => cases h
    | succ m =>
      obtain rfl := Option.some.inj h
      refine ⟨(wf_gx _ _ _ _ _ _).mpr ((wf_mkG _ _).mpr h1), ?_⟩
      rw [den_gx, den_mkG, den_G, Function.iterate_succ_apply']
      rfl
  · cases h

end Sound

end BB5.Sk1

/- Skelet 1: the accelerated machine on both half tapes, with its soundness. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

variable {tb : Program 5}

inductive LT
  | nil
  | rest
  | x (c : ℕ) (t : LT)
  | X (c : ℕ) (t : LT)
  | D (t : LT)
  | P (t : LT)
  | C0 (t : LT)
  | C1 (t : LT)
  | C2 (t : LT)
  | C3 (t : LT)
  | F0 (t : LT)
  | F1 (t : LT)
  | F2 (t : LT)
  | F3 (t : LT)
  | G0 (t : LT)
  | G1 (t : LT)
  | G2 (t : LT)
  | F (c : ℕ) (t : LT)
  | G (c : ℕ) (t : LT)
  | H (c : ℕ) (t : LT)

/- Compound words on the left -/

def Gl5 (a b c d f : ℕ) (Y : HT) : HT :=
  app Dl (xs f (app Dl (xs d (app Dl (xs c (app Dl (xs b (app Dl (xs a Y)))))))))

def Gl (Y : HT) : HT := Gl5 300 30826 72142 3076 1538 Y

def Fl2 (a b : ℕ) (Y : HT) : HT := xs a (app Dl (xs b (app C2 Y)))

def Fl (Y : HT) : HT := Fl2 10344 7640 Y

def Hl5 (a b c d f : ℕ) (Y : HT) : HT :=
  xs f (app Dl (app C1 (xs d (app Dl (app C1 (xs c (app Dl (app C1 (xs b (app Dl (app C1 (xs a (app Dl (app C1 Y))))))))))))))

def Hl (Y : HT) : HT := Hl5 299 30825 72141 3075 1537 Y

def denL (V : ℕ) (l : HT) : LT → HT
  | .nil => bl
  | .rest => l
  | .x c t => xs c (denL V l t)
  | .X c t => xs (c + V) (denL V l t)
  | .D t => app Dl (denL V l t)
  | .P t => app Pw (denL V l t)
  | .C0 t => app C0 (denL V l t)
  | .C1 t => app C1 (denL V l t)
  | .C2 t => app C2 (denL V l t)
  | .C3 t => app C3 (denL V l t)
  | .F0 t => app F0 (denL V l t)
  | .F1 t => app F1 (denL V l t)
  | .F2 t => app F2 (denL V l t)
  | .F3 t => app F3 (denL V l t)
  | .G0 t => app G0 (denL V l t)
  | .G1 t => app G1 (denL V l t)
  | .G2 t => app G2 (denL V l t)
  | .F c t => Fl^[c] (denL V l t)
  | .G c t => Gl^[c] (denL V l t)
  | .H c t => Hl^[c] (denL V l t)

/- ### More rules of the machine -/

section Rules

variable (hT : Code tb T1)
include hT

theorem r_G5 (a b c d f : ℕ) (Y Z : HT) : Rc tb (cf false Y (Gr5 a b c d f Z)) (cf false (Gl5 a b c d f Y) Z) :=
  (r_xs hT _ _ _).trans <| (r_D hT _ _).trans <| (r_xs hT _ _ _).trans <| (r_D hT _ _).trans <|
  (r_xs hT _ _ _).trans <| (r_D hT _ _).trans <| (r_xs hT _ _ _).trans <| (r_D hT _ _).trans <|
  (r_xs hT _ _ _).trans <| r_D hT _ _

theorem l_G5 (a b c d f : ℕ) (Y Z : HT) : Rc tb (cf true (Gl5 a b c d f Y) Z) (cf true Y (Gr5 a b c d f Z)) :=
  (l_D hT _ _).trans <| (l_xs hT _ _ _).trans <| (l_D hT _ _).trans <| (l_xs hT _ _ _).trans <|
  (l_D hT _ _).trans <| (l_xs hT _ _ _).trans <| (l_D hT _ _).trans <| (l_xs hT _ _ _).trans <|
  (l_D hT _ _).trans <| l_xs hT _ _ _

theorem r_G (c : ℕ) : ∀ Y Z : HT, Rc tb (cf false Y (Gr^[c] Z)) (cf false (Gl^[c] Y) Z) := by
  induction c with
  | zero => intro Y Z; exact Rc.refl _
  | succ c ih =>
    intro Y Z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    refine Rc.trans ?_ (ih (Gl Y) Z)
    unfold Gr Gl
    exact r_G5 hT _ _ _ _ _ _ _

theorem l_G (c : ℕ) : ∀ Y Z : HT, Rc tb (cf true (Gl^[c] Y) Z) (cf true Y (Gr^[c] Z)) := by
  induction c with
  | zero => intro Y Z; exact Rc.refl _
  | succ c ih =>
    intro Y Z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    refine Rc.trans ?_ (ih Y (Gr Z))
    unfold Gr Gl
    exact l_G5 hT _ _ _ _ _ _ _

theorem r_DC (Y Z : HT) : Rc tb (cf false (app Dl Y) (app C3 Z)) (cf false (app xw (app Pw Y)) Z) := by
  rw [← app_app]
  exact rule hT 4 (d := false) (d' := false) (l := Dl) (r := C3) (l' := xw ++ Pw) (r' := []) (by decide +kernel) Y Z

theorem r_C2C (Y Z : HT) : Rc tb (cf false (app C2 Y) (app C3 Z)) (cf false (app F0 Y) Z) :=
  rule hT 4 (d := false) (d' := false) (l := C2) (r := C3) (l' := F0) (r' := []) (by decide +kernel) Y Z

theorem r_C0C (Y Z : HT) : Rc tb (cf false (app C0 Y) (app C3 Z)) (cf false (app G0 Y) Z) :=
  rule hT 4 (d := false) (d' := false) (l := C0) (r := C3) (l' := G0) (r' := []) (by decide +kernel) Y Z

theorem l_F0 (Y Z : HT) : Rc tb (cf true (app F0 Y) Z) (cf false (app xw (app F1 Y)) Z) := by
  rw [← app_app]
  exact rule hT 17 (d := true) (d' := false) (l := F0) (r := []) (l' := xw ++ F1) (r' := []) (by decide +kernel) Y Z

theorem l_F1 (Y Z : HT) : Rc tb (cf true (app F1 Y) Z) (cf false (app F2 Y) Z) :=
  rule hT 11 (d := true) (d' := false) (l := F1) (r := []) (l' := F2) (r' := []) (by decide +kernel) Y Z

theorem l_F2 (Y Z : HT) : Rc tb (cf true (app F2 Y) Z) (cf false (app xw (app F3 Y)) Z) := by
  rw [← app_app]
  exact rule hT 17 (d := true) (d' := false) (l := F2) (r := []) (l' := xw ++ F3) (r' := []) (by decide +kernel) Y Z

theorem l_F3 (Y Z : HT) : Rc tb (cf true (app F3 (app xw Y)) Z) (cf false (app Dl (app C1 (app Pw Y))) Z) := by
  rw [← app_app, ← app_app, ← app_app]
  exact rule hT 17 (d := true) (d' := false) (l := F3 ++ xw) (r := []) (l' := Dl ++ (C1 ++ Pw)) (r' := []) (by decide +kernel) Y Z

theorem l_G0 (Y Z : HT) : Rc tb (cf true (app G0 Y) Z) (cf false (app xw (app G1 Y)) Z) := by
  rw [← app_app]
  exact rule hT 17 (d := true) (d' := false) (l := G0) (r := []) (l' := xw ++ G1) (r' := []) (by decide +kernel) Y Z

theorem l_G1 (Y Z : HT) : Rc tb (cf true (app G1 Y) Z) (cf false (app G2 Y) Z) :=
  rule hT 11 (d := true) (d' := false) (l := G1) (r := []) (l' := G2) (r' := []) (by decide +kernel) Y Z

theorem l_G2 (Y Z : HT) : Rc tb (cf true (app G2 Y) Z) (cf false (app xw (app Dl (app Pw Y))) Z) := by
  rw [← app_app, ← app_app]
  exact rule hT 17 (d := true) (d' := false) (l := G2) (r := []) (l' := (xw ++ Dl) ++ Pw) (r' := []) (by decide +kernel) Y Z

theorem l_P (Y Z : HT) : Rc tb (cf true (app Pw Y) Z) (cf true Y (app Pw Z)) :=
  rule hT 3 (d := true) (d' := true) (l := Pw) (r := []) (l' := []) (r' := Pw) (by decide +kernel) Y Z

theorem r_PP (Y Z : HT) : Rc tb (cf false Y (app Pw (app Pw Z))) (cf false (app xw Y) Z) := by
  rw [← app_app]
  exact rule hT 10 (d := false) (d' := false) (l := []) (r := Pw ++ Pw) (l' := xw) (r' := []) (by decide +kernel) Y Z

theorem r_Px (Y Z : HT) : Rc tb (cf false Y (app Pw (app xw Z))) (cf false (app xw Y) (app Pw Z)) := by
  rw [← app_app]
  exact rule hT 10 (d := false) (d' := false) (l := []) (r := Pw ++ xw) (l' := xw) (r' := Pw) (by decide +kernel) Y Z

theorem r_Pxs (n : ℕ) : ∀ Y Z : HT, Rc tb (cf false Y (app Pw (xs n Z))) (cf false (xs n Y) (app Pw Z)) := by
  induction n with
  | zero => intro Y Z; exact Rc.refl _
  | succ n ih => intro Y Z; rw [xs_succ, xs_succ']; exact (r_Px hT _ _).trans (ih _ _)

theorem r_PDx (Y Z : HT) : Rc tb (cf false Y (app Pw (app Dr (app xw Z)))) (cf false (app Dl (app C1 Y)) (app Pw Z)) := by
  rw [← app_app, ← app_app, ← app_app]
  exact rule hT 27 (d := false) (d' := false) (l := []) (r := (Pw ++ Dr) ++ xw) (l' := Dl ++ C1) (r' := Pw) (by decide +kernel) Y Z

theorem r_PCx (Y Z : HT) : Rc tb (cf false Y (app Pw (app C3 (app xw Z)))) (cf true Y (app Pw (app Dr (app Pw Z)))) := by
  rw [← app_app, ← app_app, ← app_app, ← app_app]
  exact rule hT 19 (d := false) (d' := true) (l := []) (r := (Pw ++ C3) ++ xw) (l' := []) (r' := (Pw ++ Dr) ++ Pw) (by decide +kernel) Y Z

theorem r_PDP (Y Z : HT) : Rc tb (cf false Y (app Pw (app Dr (app Pw Z)))) (cf false (app Dl (app C1 Y)) Z) := by
  rw [← app_app, ← app_app, ← app_app]
  exact rule hT 27 (d := false) (d' := false) (l := []) (r := (Pw ++ Dr) ++ Pw) (l' := Dl ++ C1) (r' := []) (by decide +kernel) Y Z

theorem r_PDDx (Y Z : HT) :
    Rc tb (cf false Y (app Pw (app Dr (app Dr (app xw Z))))) (cf false (app Dl (app C1 (app C2 Y))) Z) := by
  rw [← app_app, ← app_app, ← app_app, ← app_app, ← app_app]
  exact rule hT 77 (d := false) (d' := false) (l := []) (r := ((Pw ++ Dr) ++ Dr) ++ xw) (l' := (Dl ++ C1) ++ C2) (r' := [])
    (by decide +kernel) Y Z

theorem r_PDCx (Y Z : HT) :
    Rc tb (cf false Y (app Pw (app Dr (app C3 (app xw Z))))) (cf false (app Dl (app G1 Y)) (app Pw Z)) := by
  rw [← app_app, ← app_app, ← app_app, ← app_app]
  exact rule hT 31 (d := false) (d' := false) (l := []) (r := ((Pw ++ Dr) ++ C3) ++ xw) (l' := Dl ++ G1) (r' := Pw)
    (by decide +kernel) Y Z

omit hT in
theorem app_zeros (n : ℕ) : app (List.replicate n 0) bl = bl := by
  funext i
  change Late.app (List.replicate n 0) (ListBlank.mk []) = ListBlank.mk []
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change (Late.app (List.replicate n 0) (ListBlank.mk [])).cons 0 = _
    rw [ih]
    exact ListBlank.cons_head_tail (ListBlank.mk ([] : List Symbol))

theorem r_xR (Y : HT) : Rc tb (cf false (app xw Y) bl) (cf true Y (app C3 (app xw (app Pw bl)))) := by
  have h := rule hT 79 (d := false) (d' := true) (l := xw) (r := List.replicate 12 0) (l' := [])
    (r' := ((C3 ++ xw) ++ Pw) ++ List.replicate 3 0) (by decide +kernel) Y bl
  rwa [app_app, app_app, app_app, app_zeros, app_zeros] at h

theorem r_DR (Y : HT) : Rc tb (cf false (app Dl Y) bl) (cf true Y (app xw bl)) := by
  have h := rule hT 8 (d := false) (d' := true) (l := Dl) (r := List.replicate 4 0) (l' := [])
    (r' := xw ++ List.replicate 1 0) (by decide +kernel) Y bl
  rwa [app_app, app_zeros, app_zeros] at h

theorem l_L (Z : HT) : Rc tb (cf true bl (app C3 (app xw Z)))
    (cf false (app Dl (app C1 bl)) (app Pw Z)) := by
  have h := rule hT 22 (d := true) (d' := false) (l := List.replicate 2 0) (r := C3 ++ xw) (l' := Dl ++ C1) (r' := Pw)
    (by decide +kernel) bl Z
  rwa [app_app, app_app, app_zeros] at h

/-- `P D` passes the repeated block. -/
theorem r_PDG5 (a b c d f : ℕ) (Y Z : HT) :
    Rc tb (cf false Y (app Pw (app Dr (Gr5 (a + 1) (b + 1) (c + 1) (d + 1) (f + 1) Z))))
      (cf false (Hl5 a b c d f Y) (app Pw (app Dr Z))) :=
  (r_PDx hT _ _).trans <| (r_Pxs hT a _ _).trans <| (r_PDx hT _ _).trans <| (r_Pxs hT b _ _).trans <|
  (r_PDx hT _ _).trans <| (r_Pxs hT c _ _).trans <| (r_PDx hT _ _).trans <| (r_Pxs hT d _ _).trans <|
  (r_PDx hT _ _).trans <| r_Pxs hT f _ _

theorem r_PDG (c : ℕ) : ∀ Y Z : HT, Rc tb (cf false Y (app Pw (app Dr (Gr^[c] Z)))) (cf false (Hl^[c] Y) (app Pw (app Dr Z))) := by
  have one : ∀ Y Z : HT, Rc tb (cf false Y (app Pw (app Dr (Gr Z)))) (cf false (Hl Y) (app Pw (app Dr Z))) := by
    intro Y Z
    have h := r_PDG5 hT 299 30825 72141 3075 1537 Y Z
    rw [show 299 + 1 = 300 from rfl, show 30825 + 1 = 30826 from rfl, show 72141 + 1 = 72142 from rfl,
      show 3075 + 1 = 3076 from rfl, show 1537 + 1 = 1538 from rfl] at h
    unfold Gr Hl
    exact h
  induction c with
  | zero => intro Y Z; exact Rc.refl _
  | succ c ih =>
    intro Y Z
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
    exact (one _ _).trans (ih _ _)

/-- the whole pass of a counter word on the left -/
theorem c2_pass {V0 V1 : HT} (h0 : Str tb V0 V1) (Y : HT) : Rc tb (cf true (app C2 Y) V0) (cf true Y (app C3 (xs 1 V1))) :=
  (l_C2 hT _ _).trans <| (h0 _).trans <| (l_x hT _ _).trans <| l_C3 hT _ _

theorem c1_pass {V0 V1 V2 : HT} (h0 : Str tb V0 V1) (h1 : Str tb V1 V2) (Y : HT) :
    Rc tb (cf true (app C1 Y) V0) (cf true Y (app C3 (xs 1 V2))) :=
  (l_C1 hT _ _).trans <| (h0 _).trans <| c2_pass hT h1 Y

theorem c0_pass {V0 V1 V2 V3 : HT} (h0 : Str tb V0 V1) (h1 : Str tb V1 V2) (h2 : Str tb V2 V3) (Y : HT) :
    Rc tb (cf true (app C0 Y) V0) (cf true Y (app C3 (xs 2 V3))) :=
  (l_C0 hT _ _).trans <| (h0 _).trans <| (l_x hT _ _).trans <| (c1_pass hT (h1.xs hT 1) (h2.xs hT 1) Y).trans <| by
    rw [← xs_add]; exact Rc.refl _

end Rules

/- ### Left half tape operations -/

section Left

variable {V : ℕ} {l : HT}

def mkxL (n : ℕ) (t : LT) : LT := Nat.rec t (fun m _ => .x (Nat.succ m) t) n

theorem den_mkxL (n : ℕ) (t : LT) : denL V l (mkxL n t) = xs n (denL V l t) := by cases n <;> rfl

def pushxL (c : ℕ) (L : LT) : LT :=
  match L with
  | .x c' t => frc (Nat.add c c') fun c => .x c t
  | .X c' t => frc (Nat.add c c') fun c => .X c t
  | _ => .x c L

theorem den_pushxL (c : ℕ) (L : LT) : denL V l (pushxL c L) = xs c (denL V l L) := by
  cases L with
  | x c' t => simp only [pushxL, frc_eq, denL, Nat.add_eq]; exact xs_add _ _ _
  | X c' t => simp only [pushxL, frc_eq, denL, Nat.add_eq]; rw [Nat.add_assoc]; exact xs_add _ _ _
  | _ => rfl

def pushXL (c : ℕ) (L : LT) : LT :=
  match L with
  | .x c' t => frc (Nat.add c c') fun c => .X c t
  | _ => .X c L

theorem den_pushXL (c : ℕ) (L : LT) : denL V l (pushXL c L) = xs (c + V) (denL V l L) := by
  cases L with
  | x c' t =>
    simp only [pushXL, frc_eq, denL, Nat.add_eq]
    rw [show c + c' + V = c + V + c' by omega]
    exact xs_add _ _ _
  | _ => rfl

def pushGL (c : ℕ) (L : LT) : LT :=
  match L with
  | .G c' t => frc (Nat.add c c') fun c => .G c t
  | _ => .G c L

theorem den_pushGL (c : ℕ) (L : LT) : denL V l (pushGL c L) = Gl^[c] (denL V l L) := by
  cases L with
  | G c' t => simp only [pushGL, frc_eq, denL, Nat.add_eq]; exact Function.iterate_add_apply Gl c c' _
  | _ => simp only [pushGL, denL]

def pushF (c : ℕ) (L : LT) : LT :=
  match L with
  | .F c' t => frc (Nat.add c c') fun c => .F c t
  | _ => .F c L

theorem den_pushF (c : ℕ) (L : LT) : denL V l (pushF c L) = Fl^[c] (denL V l L) := by
  cases L with
  | F c' t => simp only [pushF, frc_eq, denL, Nat.add_eq]; exact Function.iterate_add_apply Fl c c' _
  | _ => simp only [pushF, denL]

/-- What is left of `t` after the word `p` (which ends in `rest`). -/
def unpre : LT → LT → Option LT
  | .rest, t => some t
  | .x c p, .x c' t => bif Nat.beq c c' then unpre p t else none
  | .X c p, .X c' t => bif Nat.beq c c' then unpre p t else none
  | .D p, .D t => unpre p t
  | .P p, .P t => unpre p t
  | .C0 p, .C0 t => unpre p t
  | .C1 p, .C1 t => unpre p t
  | .C2 p, .C2 t => unpre p t
  | .C3 p, .C3 t => unpre p t
  | _, _ => none

theorem unpre_ok : ∀ {p t t' : LT}, unpre p t = some t' → denL V l t = denL V (denL V l t') p := by
  intro p
  induction p with
  | rest =>
    intro t t' h
    have : t = t' := by cases t <;> simpa [unpre] using h
    rw [this]; rfl
  | x c p ih =>
    intro t t' h
    cases t with
    | x c' t =>
      unfold unpre at h
      cases hc : Nat.beq c c'
      · rw [hc] at h; cases h
      · rw [hc] at h
        obtain rfl := beq_iff.mp hc
        simp only [denL]; rw [ih h]
    | _ => simp [unpre] at h
  | X c p ih =>
    intro t t' h
    cases t with
    | X c' t =>
      unfold unpre at h
      cases hc : Nat.beq c c'
      · rw [hc] at h; cases h
      · rw [hc] at h
        obtain rfl := beq_iff.mp hc
        simp only [denL]; rw [ih h]
    | _ => simp [unpre] at h
  | D p ih => intro t t' h; cases t with
    | D t => simp only [denL]; rw [ih h]
    | _ => simp [unpre] at h
  | P p ih => intro t t' h; cases t with
    | P t => simp only [denL]; rw [ih h]
    | _ => simp [unpre] at h
  | C0 p ih => intro t t' h; cases t with
    | C0 t => simp only [denL]; rw [ih h]
    | _ => simp [unpre] at h
  | C1 p ih => intro t t' h; cases t with
    | C1 t => simp only [denL]; rw [ih h]
    | _ => simp [unpre] at h
  | C2 p ih => intro t t' h; cases t with
    | C2 t => simp only [denL]; rw [ih h]
    | _ => simp [unpre] at h
  | C3 p ih => intro t t' h; cases t with
    | C3 t => simp only [denL]; rw [ih h]
    | _ => simp [unpre] at h
  | _ => intro t t' h; cases t <;> simp [unpre] at h

/-- `t` behind the word `p` -/
def plug : LT → LT → LT
  | .rest, t => t
  | .x c p, t => .x c (plug p t)
  | .D p, t => .D (plug p t)
  | .C0 p, t => .C0 (plug p t)
  | .C1 p, t => .C1 (plug p t)
  | .C2 p, t => .C2 (plug p t)
  | .C3 p, t => .C3 (plug p t)
  | p, _ => p

end Left

/-- the constant word of the uni-cycle -/
def J : LT := .D <| .C2 <| .x 95 <| .C0 <| .x 7713 <| .D <| .D <| .x 1866 <| .C1 <| .x 13231 <| .D <| .x 6197 <| .C3 <|
  .x 11066 <| .D <| .x 7279 <| .C0 <| .x 10524 <| .D <| .x 7550 <| .C2 <| .x 10389 <| .D <| .x 7618 <| .C1 <|
  .x 10355 <| .D <| .x 7635 <| .C3 <| .x 10347 <| .D <| .x 7639 <| .C3 <| .x 10345 <| .D <| .x 7640 <| .C1 .rest

theorem den_plugJ (V : ℕ) (l : HT) (t : LT) : denL V l (plug J t) = denL 0 (denL V l t) J := by
  simp only [J, plug, denL]

theorem den_J (V V' : ℕ) (l : HT) : denL V l J = denL V' l J := by simp only [J, denL]

def UP : ℕ := 53946
def UT : ℕ := 215779

/-- left half tape of the uni-cycle -/
def uL (s : ℕ) (l : HT) : HT := app Dl (app C1 (xs s (denL 0 l J)))

/-- One uni-cycle: `UP` words `x` are used, `UT` strides are made on the right, `F` and `G` are written. -/
def Uni (tb : Program 5) : Prop := ∀ (m : ℕ) (l : HT) (ρ : ℕ → HT), Chain tb ρ UT →
  Rc tb (cf false (uL (m + UP + 1) l) (ρ 0)) (cf false (uL (m + 1) (Fl l)) (Gr (ρ UT)))

theorem Uni.many (hT : Code tb T1) (hU : Uni tb) : ∀ (k m : ℕ) (l : HT) (ρ : ℕ → HT), Chain tb ρ (k * UT) →
    Rc tb (cf false (uL (m + k * UP + 1) l) (ρ 0)) (cf false (uL (m + 1) (Fl^[k] l)) (Gr^[k] (ρ (k * UT)))) := by
  intro k
  induction k with
  | zero => intro m l ρ _; rw [Nat.zero_mul, Nat.zero_mul]; exact Rc.refl _
  | succ k ih =>
    intro m l ρ h
    have e : (k + 1) * UT = UT + k * UT := by ring
    have h1 := hU (m + k * UP) l ρ (fun i hi => h i (by rw [e]; exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _)))
    have h2 := ih m (Fl l) (fun i => Gr (ρ (UT + i))) (fun i hi => (h (UT + i) (by rw [e]; exact Nat.add_lt_add_left hi _)).G hT)
    rw [show m + (k + 1) * UP + 1 = m + k * UP + UP + 1 by ring, e, Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact h1.trans h2

end BB5.Sk1

/- Skelet 1: one step of the accelerated machine, and runs. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

variable {tb : Program 5}

inductive St
  | fail
  | go (d : Bool) (L : LT) (R : RT)

/-- head at the blank left end -/
noncomputable def stepB (R : RT) : St :=
  match una R with
  | .C r => (match unx r with | some r' => .go false (.D (.C1 .nil)) (.P r') | none => .fail)
  | _ => .fail

def stepF3 (t : LT) (R : RT) : St :=
  match t with
  | .x (c + 1) t => .go false (.D (.C1 (.P (mkxL c t)))) R
  | _ => .fail

/-- head moving left, until it turns -/
noncomputable def sweepL (L : LT) : RT → St :=
  LT.rec (motive := fun _ => RT → St)
    stepB
    (fun _ => .fail)
    (fun c _ ih R => ih (pushx c R))
    (fun c _ ih R => ih (pushX c R))
    (fun _ ih R => ih (.D R))
    (fun _ ih R => ih (.P R))
    (fun t ih R => match str R B 0 3 2 false with | some R' => ih (.C R') | none => .go false (.x 1 (.C1 t)) R)
    (fun t ih R => match str R B 0 2 1 false with | some R' => ih (.C R') | none => .go false (.C2 t) R)
    (fun t ih R => match str R B 0 1 1 false with | some R' => ih (.C R') | none => .go false (.x 1 (.C3 t)) R)
    (fun _ ih R => ih (.C R))
    (fun t _ R => .go false (.x 1 (.F1 t)) R)
    (fun t _ R => .go false (.F2 t) R)
    (fun t _ R => .go false (.x 1 (.F3 t)) R)
    (fun t _ R => stepF3 t R)
    (fun t _ R => .go false (.x 1 (.G1 t)) R)
    (fun t _ R => .go false (.G2 t) R)
    (fun t _ R => .go false (.x 1 (.D (.P t))) R)
    (fun _ _ _ _ => .fail)
    (fun c _ ih R => ih (pushG c R))
    (fun _ _ _ _ => .fail)
    L

/-- head in front of `P D r` -/
noncomputable def stepPD (L : LT) (r : RT) : St :=
  match una r with
  | .x (c + 1) r' => .go false (.D (.C1 L)) (.P (mkx c r'))
  | .X (c + 1) r' => .go false (.D (.C1 L)) (.P (.X c r'))
  | .D r' => (match unx r' with | some r'' => .go false (.D (.C1 (.C2 L))) r'' | none => .fail)
  | .C r' => (match unx r' with | some r'' => .go false (.D (.G1 L)) (.P r'') | none => .fail)
  | .P r' => .go false (.D (.C1 L)) r'
  | .G c r' => .go false (.H c L) (.P (.D r'))
  | _ => .fail

/-- head in front of `P r` -/
noncomputable def stepP (L : LT) (r : RT) : St :=
  match una r with
  | .nil => .go true L (.P .nil)
  | .x c r' => .go false (pushxL c L) (.P r')
  | .X c r' => .go false (pushXL c L) (.P r')
  | .D r' => stepPD L r'
  | .C r' => (match unx r' with | some r'' => .go true L (.P (.D (.P r''))) | none => .fail)
  | .P r' => .go false (pushxL 1 L) r'
  | _ => .fail

/-- head in front of `C r` -/
def stepC (L : LT) (r : RT) : St :=
  match L with
  | .x (c + 1) t => .go false (.C0 (mkxL c t)) r
  | .X (c + 1) t => .go false (.C0 (.X c t)) r
  | .D t => .go false (.x 1 (.P t)) r
  | .C0 t => .go false (.G0 t) r
  | .C2 t => .go false (.F0 t) r
  | _ => .fail

/-- head at the blank right end -/
def stepE (L : LT) : St :=
  match L with
  | .x (c + 1) t => .go true (mkxL c t) (.C (.x 1 (.P .nil)))
  | .D t => .go true t (.x 1 .nil)
  | _ => .fail

/-- head moving right, until the first counter word or `P` is handled -/
noncomputable def sweepR (R : RT) : LT → St :=
  RT.rec (motive := fun _ => LT → St)
    stepE
    (fun c _ ih L => ih (pushxL c L))
    (fun c _ ih L => ih (pushXL c L))
    (fun _ ih L => ih (.D L))
    (fun r _ L => stepC L r)
    (fun r _ L => stepP L r)
    (fun c _ ih L => ih (pushGL c L))
    (fun m k t _ L => .go false L (.pend m k t))
    (fun _ _ _ => .fail)
    R

/-- as many uni-cycles as possible -/
noncomputable def tryU (L : LT) (R : RT) : Option St :=
  match L with
  | .D (.C1 (.x s t)) => bif Nat.ble s UP then none else
      (match unpre J t with
        | none => none
        | some t' => frc (mn (Nat.div (Nat.pred s) UP) (Nat.div (cap R 0 false) UT)) fun k => bif Nat.beq k 0 then none else
            (match str R B 0 (Nat.mul k UT) 0 false with
              | none => none
              | some R' => some (.go false (.D (.C1 (mkxL (Nat.sub s (Nat.mul k UP)) (plug J (pushF k t'))))) (pushG k R'))))
  | _ => none

noncomputable def step (u : Bool) (d : Bool) (L : LT) (R : RT) : St :=
  match d with
  | true => sweepL L R
  | false =>
    match (bif u then tryU L R else none) with
    | some r => r
    | none => (match str R B 0 1 0 false with | some R' => .go true L R' | none => sweepR (una R) L)

noncomputable def run (u : Bool) (n : ℕ) : Bool → LT → RT → St :=
  Nat.rec (fun d L R => .go d L R) (fun _ ih d L R => match step u d L R with | .go d L R => ih d L R | .fail => .fail) n

section Sound

variable {e : Env}

/-- the machine configuration of a state -/
def conf (e : Env) (d : Bool) (L : LT) (R : RT) : Late.HT → DC := cf d (denL e.V e.l L) (den e R 0 0)

def Good (tb : Program 5) (e : Env) (c : Late.HT → DC) : St → Prop
  | .fail => True
  | .go d L R => wf tb e R ∧ Rc tb c (conf e d L R)

theorem den_C (t : RT) : den e (.C t) 0 0 = app C3 (den e t 0 0) := rfl
theorem den_P (t : RT) : den e (.P t) 0 0 = app Pw (den e t 0 0) := rfl
theorem den_nil : den e .nil 0 0 = bl := rfl
theorem den_X (n : ℕ) (t : RT) : den e (.X n t) 0 0 = xs (n + e.V) (den e t 0 0) := by
  change den e t (0 + n + e.V) 0 = _; rw [den_zero, Nat.zero_add]

/-- strides as a chain -/
theorem str_chain (hT : Code tb T1) {t : RT} {n : ℕ} (h : ok tb e t 0 n) : Chain tb (fun i => den e t 0 i) n :=
  fun _ hi => stride hT (ok_mono h hi (by omega))

theorem Good.trans {c c' : Late.HT → DC} {s : St} (h : Rc tb c c') (h' : Good tb e c' s) : Good tb e c s := by
  cases s with
  | fail => trivial
  | go d L R => exact ⟨h'.1, h.trans h'.2⟩

theorem stepB_ok (hT : Code tb T1) {R : RT} (hw : wf tb e R) : Good tb e (cf true bl (den e R 0 0)) (stepB R) := by
  have h := una_ok hw
  unfold stepB
  split
  · rename_i r hr
    split
    · rename_i r' hx
      rw [hr] at h
      have h' := unx_ok (R := r) h.1 hx
      refine ⟨h'.1, ?_⟩
      have e1 : den e R 0 0 = app C3 (app xw (den e r' 0 0)) := by rw [← h.2, den_C, h'.2]
      simp only [conf, denL, den_P, e1]
      exact l_L hT _
    · trivial
  · trivial

theorem sweepL_ok (hT : Code tb T1) {L : LT} : ∀ {R : RT}, wf tb e R →
    Good tb e (cf true (denL e.V e.l L) (den e R 0 0)) (sweepL L R) := by
  induction L with
  | nil => intro R hw; exact stepB_ok hT hw
  | rest => intro R hw; trivial
  | x c t ih =>
    intro R hw
    have h := pushx_ok (c := c) hw
    refine Good.trans ?_ (ih h.1)
    rw [h.2]
    exact l_xs hT _ _ _
  | X c t ih =>
    intro R hw
    have h := pushX_ok (c := c) hw
    refine Good.trans ?_ (ih h.1)
    rw [h.2]
    exact l_xs hT _ _ _
  | D t ih => intro R hw; exact Good.trans (l_D hT _ _) (ih (R := .D R) hw)
  | P t ih => intro R hw; exact Good.trans (l_P hT _ _) (ih (R := .P R) hw)
  | C3 t ih => intro R hw; exact Good.trans (l_C3 hT _ _) (ih (R := .C R) hw)
  | G c t ih =>
    intro R hw
    have h := pushG_ok (c := c) hw
    refine Good.trans ?_ (ih h.1)
    rw [h.2]
    exact l_G hT _ _ _
  | C0 t ih =>
    intro R hw
    change Good tb e _ (match str R B 0 3 2 false with | some R' => sweepL t (.C R') | none => .go false (.x 1 (.C1 t)) R)
    split
    · rename_i R' h
      have h := str_ok0 hw h
      have ch := str_chain hT h.2.1
      refine Good.trans ?_ (ih (R := .C R') h.1)
      rw [den_C, h.2.2]
      exact c0_pass hT (ch 0 (by omega)) (ch 1 (by omega)) (ch 2 (by omega)) _
    · exact ⟨hw, l_C0 hT _ _⟩
  | C1 t ih =>
    intro R hw
    change Good tb e _ (match str R B 0 2 1 false with | some R' => sweepL t (.C R') | none => .go false (.C2 t) R)
    split
    · rename_i R' h
      have h := str_ok0 hw h
      have ch := str_chain hT h.2.1
      refine Good.trans ?_ (ih (R := .C R') h.1)
      rw [den_C, h.2.2]
      exact c1_pass hT (ch 0 (by omega)) (ch 1 (by omega)) _
    · exact ⟨hw, l_C1 hT _ _⟩
  | C2 t ih =>
    intro R hw
    change Good tb e _ (match str R B 0 1 1 false with | some R' => sweepL t (.C R') | none => .go false (.x 1 (.C3 t)) R)
    split
    · rename_i R' h
      have h := str_ok0 hw h
      have ch := str_chain hT h.2.1
      refine Good.trans ?_ (ih (R := .C R') h.1)
      rw [den_C, h.2.2]
      exact c2_pass hT (ch 0 (by omega)) _
    · exact ⟨hw, l_C2 hT _ _⟩
  | F0 t => intro R hw; exact ⟨hw, l_F0 hT _ _⟩
  | F1 t => intro R hw; exact ⟨hw, l_F1 hT _ _⟩
  | F2 t => intro R hw; exact ⟨hw, l_F2 hT _ _⟩
  | F3 t =>
    intro R hw
    change Good tb e _ (stepF3 t R)
    unfold stepF3
    split
    · rename_i c t
      refine ⟨hw, ?_⟩
      simp only [conf, denL, xs_succ, den_mkxL]
      exact l_F3 hT _ _
    · trivial
  | G0 t => intro R hw; exact ⟨hw, l_G0 hT _ _⟩
  | G1 t => intro R hw; exact ⟨hw, l_G1 hT _ _⟩
  | G2 t => intro R hw; exact ⟨hw, l_G2 hT _ _⟩
  | F c t => intro R hw; trivial
  | H c t => intro R hw; trivial

theorem stepPD_ok (hT : Code tb T1) {L : LT} {r : RT} (hw : wf tb e r) :
    Good tb e (cf false (denL e.V e.l L) (app Pw (app Dr (den e r 0 0)))) (stepPD L r) := by
  have h := una_ok hw
  rw [← h.2]
  unfold stepPD
  split
  · rename_i c r' hr
    rw [hr] at h ⊢
    refine ⟨wf_mkx.mpr h.1, ?_⟩
    simp only [conf, denL, den_P, den_mkx, den_x, xs_succ]
    exact r_PDx hT _ _
  · rename_i c r' hr
    rw [hr] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [conf, denL, den_P, den_X]
    rw [show c + 1 + e.V = c + e.V + 1 by omega, xs_succ]
    exact r_PDx hT _ _
  · rename_i r' hr
    rw [hr] at h ⊢
    split
    · rename_i r'' hx
      have h' := unx_ok (R := r') h.1 hx
      refine ⟨h'.1, ?_⟩
      simp only [conf, denL, den_D, h'.2]
      exact r_PDDx hT _ _
    · trivial
  · rename_i r' hr
    rw [hr] at h ⊢
    split
    · rename_i r'' hx
      have h' := unx_ok (R := r') h.1 hx
      refine ⟨h'.1, ?_⟩
      simp only [conf, denL, den_C, den_P, h'.2]
      exact r_PDCx hT _ _
    · trivial
  · rename_i r' hr
    rw [hr] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [conf, denL, den_P]
    exact r_PDP hT _ _
  · rename_i c r' hr
    rw [hr] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [conf, denL, den_P, den_D, den_G]
    exact r_PDG hT _ _ _
  · trivial

theorem stepP_ok (hT : Code tb T1) {L : LT} {r : RT} (hw : wf tb e r) :
    Good tb e (cf false (denL e.V e.l L) (app Pw (den e r 0 0))) (stepP L r) := by
  have h := una_ok hw
  rw [← h.2]
  unfold stepP
  split
  · rename_i hr
    rw [hr] at h ⊢
    refine ⟨trivial, ?_⟩
    simp only [conf, den_P, den_nil]
    exact r_PR hT _
  · rename_i c r' hr
    rw [hr] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [conf, den_P, den_x, den_pushxL]
    exact r_Pxs hT _ _ _
  · rename_i c r' hr
    rw [hr] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [conf, den_P, den_X, den_pushXL]
    exact r_Pxs hT _ _ _
  · rename_i r' hr
    rw [hr] at h ⊢
    rw [den_D]
    exact stepPD_ok hT h.1
  · rename_i r' hr
    rw [hr] at h ⊢
    split
    · rename_i r'' hx
      have h' := unx_ok (R := r') h.1 hx
      refine ⟨h'.1, ?_⟩
      simp only [conf, den_C, den_P, den_D, h'.2]
      exact r_PCx hT _ _
    · trivial
  · rename_i r' hr
    rw [hr] at h ⊢
    refine ⟨h.1, ?_⟩
    simp only [conf, den_P, den_pushxL, xs_one]
    exact r_PP hT _ _
  · trivial

theorem stepC_ok (hT : Code tb T1) {L : LT} {r : RT} (hw : wf tb e r) :
    Good tb e (cf false (denL e.V e.l L) (app C3 (den e r 0 0))) (stepC L r) := by
  unfold stepC
  split
  · refine ⟨hw, ?_⟩
    simp only [conf, denL, den_mkxL, xs_succ]
    exact r_xC hT _ _
  · rename_i c t
    refine ⟨hw, ?_⟩
    simp only [conf, denL]
    rw [show c + 1 + e.V = c + e.V + 1 by omega, xs_succ]
    exact r_xC hT _ _
  · refine ⟨hw, ?_⟩
    simp only [conf, denL, xs_one]
    exact r_DC hT _ _
  · exact ⟨hw, r_C0C hT _ _⟩
  · exact ⟨hw, r_C2C hT _ _⟩
  · trivial

theorem stepE_ok (hT : Code tb T1) {L : LT} : Good tb e (cf false (denL e.V e.l L) bl) (stepE L) := by
  unfold stepE
  split
  · refine ⟨trivial, ?_⟩
    simp only [conf, denL, den_mkxL, xs_succ, den_C, den_x, den_P, den_nil, xs_zero]
    exact r_xR hT _
  · refine ⟨trivial, ?_⟩
    simp only [conf, denL, den_x, den_nil, xs_one]
    exact r_DR hT _
  · trivial

theorem sweepR_ok (hT : Code tb T1) {R : RT} : ∀ {L : LT}, wf tb e R →
    Good tb e (cf false (denL e.V e.l L) (den e R 0 0)) (sweepR R L) := by
  induction R with
  | nil => intro L hw; exact stepE_ok hT
  | x c r ih =>
    intro L hw
    refine Good.trans ?_ (ih (L := pushxL c L) hw)
    rw [den_x, den_pushxL]
    exact r_xs hT _ _ _
  | X c r ih =>
    intro L hw
    refine Good.trans ?_ (ih (L := pushXL c L) hw)
    rw [den_X, den_pushXL]
    exact r_xs hT _ _ _
  | D r ih => intro L hw; exact Good.trans (r_D hT _ _) (ih (L := .D L) hw)
  | G c r ih =>
    intro L hw
    refine Good.trans ?_ (ih (L := pushGL c L) hw)
    rw [den_G, den_pushGL]
    exact r_G hT _ _ _
  | C r => intro L hw; rw [den_C]; exact stepC_ok hT hw
  | P r => intro L hw; rw [den_P]; exact stepP_ok hT hw
  | pend m k t => intro L hw; exact ⟨hw, Rc.refl _⟩
  | hole m k => intro L hw; trivial

theorem tryU_ok (hT : Code tb T1) (hU : Uni tb) {L : LT} {R : RT} {r : St} (hw : wf tb e R) (h : tryU L R = some r) :
    Good tb e (conf e false L R) r := by
  unfold tryU at h
  split at h
  · rename_i s t
    cases hs : Nat.ble s UP
    · rw [hs, cond_false] at h
      split at h
      · cases h
      · rename_i t' ht
        rw [frc_eq] at h
        generalize hk : mn (Nat.div (Nat.pred s) UP) (Nat.div (cap R 0 false) UT) = k at h
        cases h0 : Nat.beq k 0
        · rw [h0, cond_false] at h
          split at h
          · cases h
          · rename_i R' hR
            obtain rfl := Option.some.inj h
            have h1 := str_ok0 hw hR
            have hsU : ¬ s ≤ UP := fun h' => by rw [Nat.ble_eq.mpr h'] at hs; cases hs
            have hk1 : k ≤ (s - 1) / UP := by rw [← hk]; exact (mn_le _ _).1
            have hk2 : k * UP ≤ s - 1 := (Nat.le_div_iff_mul_le (by decide)).mp hk1
            obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk2
            have hsm : s = m + k * UP + 1 := by omega
            have h2 := pushG_ok (c := k) h1.1
            refine ⟨h2.1, ?_⟩
            have key := hU.many hT k m (denL e.V e.l t') (fun i => den e R 0 i) (str_chain hT h1.2.1)
            have e1 : denL e.V e.l (.D (.C1 (.x s t))) = uL (m + k * UP + 1) (denL e.V e.l t') := by
              simp only [denL, uL]
              rw [unpre_ok ht, hsm, den_J e.V 0]
            have e2 : denL e.V e.l (.D (.C1 (mkxL (Nat.sub s (Nat.mul k UP)) (plug J (pushF k t'))))) =
                uL (m + 1) (Fl^[k] (denL e.V e.l t')) := by
              simp only [denL, uL, den_mkxL, den_plugJ, den_pushF]
              rw [show Nat.sub s (Nat.mul k UP) = m + 1 by change s - k * UP = m + 1; omega]
            unfold conf
            rw [e1, e2, h2.2, h1.2.2]
            exact key
        · rw [h0] at h; cases h
    · rw [hs] at h; cases h
  · cases h

theorem step_ok (hT : Code tb T1) {u : Bool} (hU : u = true → Uni tb) {d : Bool} {L : LT} {R : RT} (hw : wf tb e R) :
    Good tb e (conf e d L R) (step u d L R) := by
  cases d with
  | true => exact sweepL_ok hT hw
  | false =>
    unfold step
    dsimp only
    split
    · rename_i r h
      cases u with
      | false => cases h
      | true => exact tryU_ok hT (hU rfl) hw h
    · split
      · rename_i R' h
        have h := str_ok0 hw h
        refine ⟨h.1, ?_⟩
        unfold conf
        rw [h.2.2]
        exact stride hT h.2.1 _
      · have h := una_ok hw
        unfold conf
        rw [← h.2]
        exact sweepR_ok hT h.1

theorem run_ok (hT : Code tb T1) {u : Bool} (hU : u = true → Uni tb) : ∀ (n : ℕ) {d : Bool} {L : LT} {R : RT},
    wf tb e R → Good tb e (conf e d L R) (run u n d L R) := by
  intro n
  induction n with
  | zero => intro d L R hw; exact ⟨hw, Rc.refl _⟩
  | succ n ih =>
    intro d L R hw
    have h1 := step_ok hT hU (d := d) (L := L) hw
    change Good tb e _ (match step u d L R with | .go d L R => run u n d L R | .fail => .fail)
    cases hs : step u d L R with
    | fail => trivial
    | go d' L' R' =>
      rw [hs] at h1
      dsimp only
      have h2 := ih (d := d') (L := L') h1.1
      cases hr : run u n d' L' R' with
      | fail => trivial
      | go d'' L'' R'' =>
        rw [hr] at h2
        exact ⟨h2.1, h1.2.trans h2.2⟩

end Sound

end BB5.Sk1

/- Skelet 1: the uni-cycle, the final loop, and the certificate, given that the start-up phase reaches the loop. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

variable {tb : Program 5}

/-- carry out all pending strides -/
noncomputable def fl : ℕ → RT → RT
  | 0, R => R
  | n + 1, R => match una R with
    | .x c t => .x c (fl n t)
    | .X c t => .X c (fl n t)
    | .D t => .D (fl n t)
    | .C t => .C (fl n t)
    | .P t => .P (fl n t)
    | .G c t => .G c (fl n t)
    | R => R

def eqR : RT → RT → Bool
  | .nil, .nil => true
  | .x c t, .x c' t' => bif Nat.beq c c' then eqR t t' else false
  | .X c t, .X c' t' => bif Nat.beq c c' then eqR t t' else false
  | .D t, .D t' => eqR t t'
  | .C t, .C t' => eqR t t'
  | .P t, .P t' => eqR t t'
  | .G c t, .G c' t' => bif Nat.beq c c' then eqR t t' else false
  | .hole m k, .hole m' k' => Nat.beq m m' && Nat.beq k k'
  | _, _ => false

theorem eqR_eq : ∀ {A B : RT}, eqR A B = true → A = B := by
  have key : ∀ {c c' : ℕ} {b : Bool}, (bif Nat.beq c c' then b else false) = true → c = c' ∧ b = true := by
    intro c c' b h
    cases hc : Nat.beq c c'
    · rw [hc] at h; cases h
    · rw [hc] at h; exact ⟨beq_iff.mp hc, h⟩
  intro A
  induction A with
  | nil => intro B h; cases B <;> simp_all [eqR]
  | x c t ih => intro B h; cases B with
    | x c' t' => obtain ⟨h1, h2⟩ := key (b := eqR t t') h; rw [h1, ih h2]
    | _ => simp [eqR] at h
  | X c t ih => intro B h; cases B with
    | X c' t' => obtain ⟨h1, h2⟩ := key (b := eqR t t') h; rw [h1, ih h2]
    | _ => simp [eqR] at h
  | D t ih => intro B h; cases B with
    | D t' => rw [ih h]
    | _ => simp [eqR] at h
  | C t ih => intro B h; cases B with
    | C t' => rw [ih h]
    | _ => simp [eqR] at h
  | P t ih => intro B h; cases B with
    | P t' => rw [ih h]
    | _ => simp [eqR] at h
  | G c t ih => intro B h; cases B with
    | G c' t' => obtain ⟨h1, h2⟩ := key (b := eqR t t') h; rw [h1, ih h2]
    | _ => simp [eqR] at h
  | pend m k t ih => intro B h; cases B <;> simp [eqR] at h
  | hole m k => intro B h; cases B with
    | hole m' k' =>
      simp only [eqR, Bool.and_eq_true, beq_iff] at h
      rw [h.1, h.2]
    | _ => simp [eqR] at h

theorem fl_ok {e : Env} : ∀ (n : ℕ) {R : RT}, wf tb e R → den e (fl n R) 0 0 = den e R 0 0 := by
  intro n
  induction n with
  | zero => intro R _; rfl
  | succ n ih =>
    intro R hw
    have h := una_ok hw
    rw [← h.2]
    unfold fl
    cases hu : una R with
    | nil => rfl
    | x c t => rw [hu] at h; dsimp only; rw [den_x, den_x, ih (R := t) h.1]
    | X c t => rw [hu] at h; dsimp only; rw [den_X, den_X, ih (R := t) h.1]
    | D t => rw [hu] at h; dsimp only; rw [den_D, den_D, ih (R := t) h.1]
    | C t => rw [hu] at h; dsimp only; rw [den_C, den_C, ih (R := t) h.1]
    | P t => rw [hu] at h; dsimp only; rw [den_P, den_P, ih (R := t) h.1]
    | G c t => rw [hu] at h; dsimp only; rw [den_G, den_G, ih (R := t) h.1]
    | pend m k t => rfl
    | hole m k => rfl

def isRest : LT → Bool
  | .rest => true
  | _ => false

/-- The run of `n` steps ends in the given state; `g` says whether something may lie behind the left word. -/
noncomputable def chk (u : Bool) (n : ℕ) (d : Bool) (L : LT) (R : RT) (d' : Bool) (L' : LT) (R' : RT) (g : Bool) : Bool :=
  match run u n d L R with
  | .fail => false
  | .go d1 L1 R1 => (d1 == d') && (match unpre L' L1 with | none => false | some t => g || isRest t) && eqR (fl 5000 R1) R'

theorem chk_ok {e : Env} (hT : Code tb T1) {u : Bool} (hU : u = true → Uni tb) {n : ℕ} {d d' : Bool} {L L' : LT} {R R' : RT}
    {g : Bool} (hw : wf tb e R) (h : chk u n d L R d' L' R' g = true) :
    ∃ l', (g = false → l' = e.l) ∧ Rc tb (conf e d L R) (cf d' (denL e.V l' L') (den e R' 0 0)) := by
  have hr := run_ok (e := e) hT hU n (d := d) (L := L) hw
  unfold chk at h
  split at h
  · cases h
  · rename_i d1 L1 R1 h1
    rw [h1] at hr
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hd, hL⟩, hR⟩ := h
    obtain rfl : d1 = d' := by simpa using hd
    split at hL
    · cases hL
    · rename_i t ht
      refine ⟨denL e.V e.l t, ?_, ?_⟩
      · rintro rfl
        cases t <;> simp_all [isRest, denL]
      · rw [← eqR_eq hR, fl_ok _ hr.1, ← unpre_ok ht]
        exact hr.2

/- ### The uni-cycle -/

def uL' (n : ℕ) (t : LT) : LT := .D (.C1 (.X n (plug J t)))
def Ft2 (a b : ℕ) (t : LT) : LT := .x a (.D (.x b (.C2 t)))
def Ft (t : LT) : LT := Ft2 10344 7640 t

theorem den_Ft2 (V : ℕ) (l : HT) (a b : ℕ) (t : LT) : denL V l (Ft2 a b t) = Fl2 a b (denL V l t) := rfl

theorem den_Ft (V : ℕ) (l : HT) (t : LT) : denL V l (Ft t) = Fl (denL V l t) := by
  unfold Ft Fl; exact den_Ft2 V l 10344 7640 t

set_option maxHeartbeats 0 in
theorem uni_run : chk false 320 false (uL' 53947 .rest) (.hole 0 UT) false (uL' 1 (Ft .rest))
    (gx 300 30826 72142 3076 1538 (.hole UT UT)) false = true := by decide +kernel

theorem den_gx' {e : Env} (a b c d f : ℕ) (t : RT) : den e (gx a b c d f t) 0 0 = Gr5 a b c d f (den e t 0 0) := by
  unfold gx Gr5
  simp only [den_x, den_D]

theorem den_uL' (n m : ℕ) (l : HT) (t : LT) : denL m l (uL' n t) = uL (n + m) (denL m l t) := by
  simp only [uL', denL, uL, den_plugJ]

theorem uni (hT : Code tb T1) : Uni tb := by
  intro m l ρ h
  obtain ⟨l', h1, h2⟩ := chk_ok (e := ⟨m, l, ρ⟩) hT (u := false) (by simp) (show wf tb ⟨m, l, ρ⟩ (.hole 0 UT) from ⟨Nat.zero_le _, h⟩) uni_run
  rw [h1 rfl] at h2
  unfold conf at h2
  dsimp only at h2
  have e3 : den ⟨m, l, ρ⟩ (gx 300 30826 72142 3076 1538 (.hole UT UT)) 0 0 = Gr (ρ UT) := by
    rw [den_gx']; rfl
  have e4 : den ⟨m, l, ρ⟩ (.hole 0 UT) 0 0 = ρ 0 := rfl
  rw [den_uL', den_uL', den_Ft, e3, e4, show 53947 + m = m + UP + 1 by change 53947 + m = m + 53946 + 1; omega,
    Nat.add_comm 1 m] at h2
  exact h2

/- ### The loop -/

def K : RT := .x 7639 <| .D <| .x 10347 <| .C <| .x 7635 <| .D <| .x 10355 <| .C <| .x 7619 <| .D <| .x 10387 <| .C <|
  .x 7555 <| .D <| .x 10515 <| .C <| .x 7299 <| .D <| .x 11027 <| .C <| .x 6275 <| .D <| .x 13075 <| .C <|
  .x 2179 <| .D <| .D <| .x 7088 <| .C <| .x 1 <| .C <| .x 3849 <| .P .nil

set_option maxHeartbeats 0 in
theorem loop_run : chk true 300 false (.C0 .rest) K false (.C0 (Ft .rest)) K false = true := by decide +kernel

/-- the unknown left half tape itself -/
def e0 : Env := ⟨0, id, fun _ => bl⟩

/-- right half tape of the loop -/
def KH : HT := den e0 K 0 0

def noHole : RT → Bool
  | .nil => true
  | .x _ t => noHole t
  | .D t => noHole t
  | .C t => noHole t
  | .P t => noHole t
  | _ => false

theorem den_const {e : Env} {t : RT} : ∀ {s n : ℕ}, noHole t = true → ∀ i j : Late.HT, den e t s n i = den e t s n j := by
  have hx : ∀ (n : ℕ) {Y : HT}, (∀ i j, Y i = Y j) → ∀ i j, xs n Y i = xs n Y j :=
    fun n Y h i j => congrArg (rep xw n) (h i j)
  have ha : ∀ (u : List Symbol) {Y : HT}, (∀ i j, Y i = Y j) → ∀ i j, app u Y i = app u Y j :=
    fun u Y h i j => congrArg (Late.app u) (h i j)
  induction t with
  | nil => intro s n _; exact hx _ fun _ _ => rfl
  | x c t ih => intro s n h; exact ih h
  | D t ih => intro s n h; exact hx _ (ha _ (ih h))
  | C t ih => intro s n h; exact hx _ (ha _ (ih h))
  | P t ih => intro s n h; exact hx _ (ha _ (ih h))
  | _ => intro s n h; cases h

theorem KH_const (i j : Late.HT) : KH i = KH j := den_const (by decide) i j

/-- the word written in each round -/
def wx : ℕ → List Symbol
  | 0 => []
  | n + 1 => xw ++ wx n

theorem wx_app (n : ℕ) (Y : HT) : app (wx n) Y = xs n Y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [wx, app_app, ih, xs_succ]

def Fw (a b : ℕ) : List Symbol := wx a ++ (Dl ++ (wx b ++ C2))

theorem Fw_app (a b : ℕ) (Y : HT) : app (Fw a b) Y = Fl2 a b Y := by
  rw [Fw, app_app, app_app, app_app, wx_app, wx_app, Fl2]

theorem Fw_one (a b : ℕ) : (1 : Symbol) ∈ Fw a b := by
  refine List.mem_append_right _ (List.mem_append_left _ ?_)
  decide

theorem Fw_eq (Y : HT) : app (Fw 10344 7640) Y = Fl Y := by unfold Fl; exact Fw_app 10344 7640 Y

theorem loop (hT : Code tb T1) : Rc tb (cf false (app C0 id) KH) (cf false (app C0 (app (Fw 10344 7640) id)) KH) := by
  obtain ⟨l', h1, h2⟩ := chk_ok (e := e0) hT (u := true) (fun _ => uni hT) (show wf tb e0 K from trivial) loop_run
  rw [h1 rfl] at h2
  have e2 : denL e0.V e0.l (.C0 (Ft .rest)) = app C0 (Fl id) := by
    change app C0 (denL e0.V e0.l (Ft .rest)) = _
    rw [den_Ft]; rfl
  rw [Fw_eq, ← e2]
  exact h2

/-- The start-up phase: from the blank tape the machine reaches the loop, with some left half tape. -/
def Startup (tb : Program 5) : Prop :=
  ∃ n l, Go tb n ⟨false, 0, ListBlank.mk [], ListBlank.mk []⟩ ⟨false, 0, KH l, Late.app C0 l⟩

theorem loop_cert {u : List Symbol} (h1 : (1 : Symbol) ∈ u)
    (hl : Rc tb (cf false (app C0 id) KH) (cf false (app C0 (app u id)) KH)) (hS : Startup tb) : TabReg tb := by
  obtain ⟨n, l, h0⟩ := hS
  obtain ⟨p, hp⟩ := hl
  have hl : ∀ i, Go tb p ⟨false, 0, KH l, Late.app C0 i⟩ ⟨false, 0, KH l, Late.app C0 (Late.app u i)⟩ := by
    intro i
    have := hp i
    simp only [cf, Bool.false_eq_true, if_false, app, id] at this
    rw [KH_const l i]
    exact this
  refine shift_reg h0 (Nat.pos_of_ne_zero ?_) hl h1
  rintro rfl
  have h2 := hl (num 0) (stopper tb) (fun k m h => by rw [stopper_ongoing, h])
  have h2 := Option.some.inj h2
  simp only [DC.view, Bool.false_eq_true, if_false, Cfg.mk.injEq, Tape.mk.injEq, true_and, and_true] at h2
  rw [num_app, num_app, num_app] at h2
  have h3 := num_inj h2
  have h4 := congrArg (· / 2 ^ C0.length) h3
  simp only [wnum_div] at h4
  have := wnum_pos h1 0
  omega

/-- Skelet 1 has a finite certificate if its start-up phase reaches the loop. -/
theorem skelet1 (hT : Code tb T1) (hS : Startup tb) : TabReg tb := loop_cert (Fw_one _ _) (loop hT) hS

end BB5.Sk1

/- The accelerated run in the form that the kernel evaluates: every run of words `x` is stored with the word in front of it. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

/-- plain application; the number is computed where it is used -/
def frc {α : Type} (x : ℕ) (f : ℕ → α) : α := f x

theorem frc_eq {α : Type} (x : ℕ) (f : ℕ → α) : frc x f = f x := rfl

/-- right half tape: token, run behind it, rest. `E m k r t`: `D`, then `x^r t` after `m` strides, `k` are possible.
`W r t`: the blocks `D x^a` for the numbers `a` of a list that is a variable, then `D x^r t` -/
inductive RZ
  | nil
  | D (r : ℕ) (t : RZ)
  | C (r : ℕ) (t : RZ)
  | P (r : ℕ) (t : RZ)
  | G (c r : ℕ) (t : RZ)
  | E (m k r : ℕ) (t : RZ)
  | W (r : ℕ) (t : RZ)

/-- rare words on the left -/
inductive Rr
  | F0 | F1 | F2 | F3 | G0 | G1 | G2
  | F (c : ℕ) | G (c : ℕ) | H (c : ℕ) | W

/-- left half tape: token, run beyond it, rest -/
inductive LZ
  | nil
  | rest
  | D (r : ℕ) (t : LZ)
  | C0 (r : ℕ) (t : LZ)
  | C1 (r : ℕ) (t : LZ)
  | C2 (r : ℕ) (t : LZ)
  | C3 (r : ℕ) (t : LZ)
  | P (r : ℕ) (t : LZ)
  | Q (w : Rr) (r : ℕ) (t : LZ)

/-- `L` head left at the left end of the run `m`; `S` try a stride; `R` go right; `P` carry `P` right; `U` try uni-cycles -/
inductive Mo
  | L | S | R | P | U

inductive Fi
  | fail
  | at (o : Mo) (a : ℕ) (L : LZ) (m : ℕ) (R : RZ)

abbrev Kn := Mo → ℕ → LZ → ℕ → RZ → Fi

/-- continuation: new front run, new rest -/
abbrev Ck := ℕ → RZ → Fi

abbrev SK := ℕ → ℕ → ℕ → ℕ → Ck → Fi → Fi

noncomputable def capZ (t : RZ) : ℕ → Bool → ℕ :=
  RZ.rec (motive := fun _ => ℕ → Bool → ℕ) (fun _ _ => 0) (fun r _ ih _ _ => ih r false)
    (fun r _ ih s g => mn (Bool.rec s (Nat.sub (Nat.mul 2 s) 4) g) (Nat.div (ih r true) 4))
    (fun r t _ _ _ => RZ.rec (motive := fun _ => ℕ → ℕ) (fun r => Nat.rec huge (fun _ _ => 0) r) (fun _ _ _ _ => 0)
      (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ _ _ => 0) (fun _ _ _ _ _ _ => 0) (fun _ _ _ _ => 0) t r)
    (fun _ r _ ih _ _ => ih r false) (fun m k _ _ _ _ _ => Nat.sub k m) (fun r _ ih _ _ => ih r false) t

noncomputable def zCut (r : ℕ) (t : RZ) (n o : ℕ) (k : Ck) (z : Fi) : Fi :=
  frc (capZ t r false) fun c => Bool.rec z (frc n fun n => k o (.E n c r t)) (Nat.ble n c)

noncomputable def zD (r : ℕ) (t : RZ) (ih : SK) : SK := fun b _ n o k z =>
  Nat.rec (zCut r t n o k z) (fun b _ => ih b r n r (fun r t => k o (.D r t)) z) b

noncomputable def zC (r : ℕ) (_ : RZ) (ih : SK) : SK := fun b s n o k z =>
  Bool.rec z (Nat.rec z (fun j _ => frc (Nat.add r (Nat.mul 2 j)) fun s => ih b s (Nat.mul 4 (Nat.succ j)) (Nat.add s 2)
    (fun r t => frc (Nat.sub o n) fun o => k o (.C r t)) z) n) (Nat.ble n s)

noncomputable def zP (r : ℕ) (t : RZ) (_ : SK) : SK := fun _ _ _ o k z =>
  RZ.rec (motive := fun _ => ℕ → ℕ → Ck → Fi → Fi) (fun r o k z => Nat.rec (k o (.P 0 .nil)) (fun _ _ => z) r)
    (fun _ _ _ _ _ _ z => z) (fun _ _ _ _ _ _ z => z) (fun _ _ _ _ _ _ z => z) (fun _ _ _ _ _ _ _ z => z)
    (fun _ _ _ _ _ _ _ _ z => z) (fun _ _ _ _ _ _ z => z) t r o k z

/-- `n` strides on `x^s t`; `o` is the front run of the result before the strides are taken off -/
noncomputable def strZ (t : RZ) : SK :=
  RZ.rec (motive := fun _ => SK) (fun _ _ _ _ _ z => z) zD zC zP
    (fun c r _ ih b _ n o k z => ih b r n r (fun r t => k o (.G c r t)) z)
    (fun m c r t _ _ _ n o k z => frc (Nat.add m n) fun m => Bool.rec z (k o (.E m c r t)) (Nat.ble m c))
    (fun r _ ih b _ n o k z => ih b r n r (fun r t => k o (.W r t)) z) t

def BZ : ℕ := 2

noncomputable def unxZ (r : ℕ) (t : RZ) (k : Ck) : Fi :=
  Nat.rec (RZ.rec (motive := fun _ => Ck → Fi) (fun _ => .fail) (fun _ _ _ _ => .fail) (fun _ _ _ _ => .fail)
      (fun _ _ _ _ => .fail)
      (fun c r t _ k => Nat.rec .fail (fun c _ => k 299 (.D 30826 (.D 72142 (.D 3076 (.D 1538
        (Nat.rec (.D r t) (fun j _ => .D 0 (.G (Nat.succ j) r t)) c)))))) c)
      (fun _ _ _ _ _ _ => .fail) (fun _ _ _ _ => .fail) t k)
    (fun j _ => k j t) r

/- modes -/

noncomputable def qL (w : Rr) (r : ℕ) (t : LZ) (rec : ℕ → RZ → Kn → Fi) : ℕ → RZ → Kn → Fi := fun m R ih =>
  Rr.rec (motive := fun _ => ℕ → LZ → (ℕ → RZ → Kn → Fi) → ℕ → RZ → Kn → Fi)
    (fun r t _ m R ih => ih .S 1 (.Q .F1 r t) m R) (fun r t _ m R ih => ih .S 0 (.Q .F2 r t) m R)
    (fun r t _ m R ih => ih .S 1 (.Q .F3 r t) m R)
    (fun r t _ m R ih => Nat.rec .fail (fun j _ => ih .S 0 (.D 0 (.C1 0 (.P j t))) m R) r)
    (fun r t _ m R ih => ih .S 1 (.Q .G1 r t) m R) (fun r t _ m R ih => ih .S 0 (.Q .G2 r t) m R)
    (fun r t _ m R ih => ih .S 1 (.D 0 (.P r t)) m R)
    (fun _ _ _ _ _ _ _ => .fail) (fun c r _ rec m R ih => rec r (.G c m R) ih) (fun _ _ _ _ _ _ _ => .fail)
    (fun r _ rec m R ih => rec r (.W m R) ih) w r t rec m R ih

/-- blank left end -/
noncomputable def nL (m : ℕ) (R : RZ) (ih : Kn) : Fi :=
  Nat.rec (RZ.rec (motive := fun _ => Kn → Fi) (fun _ => .fail) (fun _ _ _ _ => .fail)
      (fun r t _ ih => unxZ r t fun q t => ih .P q (.D 0 (.C1 0 .nil)) 0 t) (fun _ _ _ _ => .fail) (fun _ _ _ _ _ => .fail)
      (fun _ _ _ _ _ _ => .fail) (fun _ _ _ _ => .fail) R ih) (fun _ _ => .fail) m

noncomputable def gL (ih : Kn) (_ : ℕ) (L : LZ) (m : ℕ) (R : RZ) : Fi :=
  LZ.rec (motive := fun _ => ℕ → RZ → Kn → Fi) nL (fun _ _ _ => .fail)
    (fun r _ rec m R ih => rec r (.D m R) ih)
    (fun r t rec m R ih => strZ R BZ m 3 m (fun r' R => rec r (.C (Nat.add r' 2) R) ih) (ih .S 1 (.C1 r t) m R))
    (fun r t rec m R ih => strZ R BZ m 2 m (fun r' R => rec r (.C (Nat.add r' 1) R) ih) (ih .S 0 (.C2 r t) m R))
    (fun r t rec m R ih => strZ R BZ m 1 m (fun r' R => rec r (.C (Nat.add r' 1) R) ih) (ih .R 1 (.C3 r t) m R))
    (fun r _ rec m R ih => rec r (.C m R) ih) (fun r _ rec m R ih => rec r (.P m R) ih) qL L m R ih

noncomputable def gS (ih : Kn) (a : ℕ) (L : LZ) (m : ℕ) (R : RZ) : Fi :=
  strZ R BZ m 1 m (fun r R => frc (Nat.add a r) fun r => ih .L 0 L r R) (ih .R a L m R)

/-- `C` meets no `x` -/
noncomputable def cR (L : LZ) (r : ℕ) (t : RZ) (ih : Kn) : Fi :=
  LZ.rec (motive := fun _ => ℕ → RZ → Kn → Fi) (fun _ _ _ => .fail) (fun _ _ _ => .fail)
    (fun l t _ r R ih => ih .S 1 (.P l t) r R) (fun l t _ r R ih => ih .S 0 (.Q .G0 l t) r R) (fun _ _ _ _ _ _ => .fail)
    (fun l t _ r R ih => ih .S 0 (.Q .F0 l t) r R) (fun _ _ _ _ _ _ => .fail) (fun _ _ _ _ _ _ => .fail)
    (fun _ _ _ _ _ _ _ => .fail) L r t ih

/-- blank right end, no `x` in front -/
noncomputable def eR (L : LZ) (ih : Kn) : Fi :=
  LZ.rec (motive := fun _ => Kn → Fi) (fun _ => .fail) (fun _ => .fail) (fun r t _ ih => ih .L 0 t (Nat.succ r) .nil)
    (fun _ _ _ _ => .fail) (fun _ _ _ _ => .fail) (fun _ _ _ _ => .fail) (fun _ _ _ _ => .fail) (fun _ _ _ _ => .fail)
    (fun _ _ _ _ _ => .fail) L ih

noncomputable def gR (ih : Kn) (a : ℕ) (L : LZ) (m : ℕ) (R : RZ) : Fi :=
  frc (Nat.add a m) fun v => RZ.rec (motive := fun _ => ℕ → LZ → Kn → Fi)
    (fun v L ih => Nat.rec (eR L ih) (fun j _ => ih .L 0 L j (.C 1 (.P 0 .nil))) v)
    (fun r _ rec v L ih => rec r (.D v L) ih)
    (fun r t _ v L ih => Nat.rec (cR L r t ih) (fun j _ => ih .S 0 (.C0 j L) r t) v)
    (fun r t _ v L ih => frc (Nat.add v r) fun v => ih .P v L 0 t)
    (fun c r _ rec v L ih => rec r (.Q (.G c) v L) ih)
    (fun m _ r t _ v L ih => strZ t BZ r m r (fun r t => ih .R r (.D v L) 0 t) .fail)
    (fun r _ rec v L ih => rec r (.Q .W v L) ih) R v L ih

/-- `P D` in front, no `x` behind it -/
noncomputable def pD0 (t : RZ) (a : ℕ) (L : LZ) (ih : Kn) : Fi :=
  RZ.rec (motive := fun _ => ℕ → LZ → Kn → Fi) (fun _ _ _ => .fail)
    (fun r t _ a L ih => unxZ r t fun q t => ih .S 0 (.D 0 (.C1 0 (.C2 a L))) q t)
    (fun r t _ a L ih => unxZ r t fun q t => ih .P q (.D 0 (.Q .G1 a L)) 0 t)
    (fun r t _ a L ih => ih .U 0 (.D 0 (.C1 a L)) r t) (fun c r t _ a L ih => ih .P 0 (.Q (.H c) a L) 0 (.D r t))
    (fun m _ r t _ a L ih => strZ t BZ r m r (fun r t => unxZ r t fun q t => ih .S 0 (.D 0 (.C1 0 (.C2 a L))) q t) .fail)
    (fun _ _ _ _ _ _ => .fail) t a L ih

/-- `P D` in front -/
noncomputable def pD (r : ℕ) (t : RZ) (a : ℕ) (L : LZ) (ih : Kn) : Fi :=
  Nat.rec (pD0 t a L ih) (fun j _ => ih .P j (.D 0 (.C1 a L)) 0 t) r

noncomputable def gP (ih : Kn) (a : ℕ) (L : LZ) (_ : ℕ) (R : RZ) : Fi :=
  RZ.rec (motive := fun _ => ℕ → LZ → Kn → Fi) (fun a L ih => ih .L 0 L a (.P 0 .nil)) (fun r t _ a L ih => pD r t a L ih)
    (fun r t _ a L ih => unxZ r t fun q t => ih .L 0 L a (.P 0 (.D 0 (.P q t)))) (fun r t _ a L ih => ih .S (Nat.succ a) L r t)
    (fun _ _ _ _ _ _ _ => .fail)
    (fun m _ r t _ a L ih => strZ t BZ r m r (fun r t => pD r t a L ih) .fail) (fun _ _ _ _ _ _ => .fail) R a L ih

def eqRr : Rr → Rr → Bool
  | .F0, .F0 => true | .F1, .F1 => true | .F2, .F2 => true | .F3, .F3 => true
  | .G0, .G0 => true | .G1, .G1 => true | .G2, .G2 => true | .W, .W => true
  | .F c, .F c' => Nat.beq c c' | .G c, .G c' => Nat.beq c c' | .H c, .H c' => Nat.beq c c'
  | _, _ => false

/-- remainder of the left half tape after a pattern that ends in `rest` (or in the blank end) -/
def unpZ : LZ → LZ → Option LZ
  | .rest, t => some t
  | .nil, .nil => some .nil
  | .Q w r p, .Q w' r' t => bif eqRr w w' && Nat.beq r r' then unpZ p t else none
  | .D r p, .D r' t => bif Nat.beq r r' then unpZ p t else none
  | .C0 r p, .C0 r' t => bif Nat.beq r r' then unpZ p t else none
  | .C1 r p, .C1 r' t => bif Nat.beq r r' then unpZ p t else none
  | .C2 r p, .C2 r' t => bif Nat.beq r r' then unpZ p t else none
  | .C3 r p, .C3 r' t => bif Nat.beq r r' then unpZ p t else none
  | .P r p, .P r' t => bif Nat.beq r r' then unpZ p t else none
  | _, _ => none

def JZ (t : LZ) : LZ := .D 0 <| .C2 95 <| .C0 7713 <| .D 0 <| .D 1866 <| .C1 13231 <| .D 6197 <| .C3 11066 <| .D 7279 <|
  .C0 10524 <| .D 7550 <| .C2 10389 <| .D 7618 <| .C1 10355 <| .D 7635 <| .C3 10347 <| .D 7639 <| .C3 10345 <| .D 7640 t

/-- `F^k` in front of `x^r t` -/
def pFZ (k r : ℕ) (t : LZ) : LZ :=
  bif Nat.beq r 0 then (match t with | .Q (.F c) r' t' => .Q (.F (Nat.add c k)) r' t' | _ => .Q (.F k) r t) else .Q (.F k) r t

/-- `G^k` in front of `x^r t` -/
def pGZ (k r : ℕ) (t : RZ) : RZ :=
  bif Nat.beq r 0 then (match t with | .G c r' t' => .G (Nat.add c k) r' t' | _ => .G k r t) else .G k r t

noncomputable def uni1 (s : ℕ) (r : ℕ) (t : LZ) (m : ℕ) (R : RZ) (ih : Kn) (z : Fi) : Fi :=
  frc (mn (Nat.div (Nat.pred s) UP) (Nat.div (capZ R m false) UT)) fun k => Nat.rec z (fun j _ =>
    strZ R BZ m (Nat.mul (Nat.succ j) UT) m (fun m' R => ih .S 0 (.D 0 (.C1 (Nat.sub s (Nat.mul (Nat.succ j) UP))
      (JZ (.C1 0 (pFZ (Nat.succ j) r t))))) 0 (pGZ (Nat.succ j) m' R)) .fail) k

noncomputable def gU (ih : Kn) (a : ℕ) (L : LZ) (m : ℕ) (R : RZ) : Fi :=
  match a, L with
  | 0, .D 0 (.C1 s t) => bif Nat.ble s UP then ih .S a L m R else
    (match unpZ (JZ .rest) t with
      | some (.C1 r t) => uni1 s r t m R ih (ih .S a L m R)
      | _ => ih .S a L m R)
  | _, _ => ih .S a L m R

noncomputable def zrun (n : ℕ) : Kn :=
  Nat.rec (fun o a L m R => .at o a L m R)
    (fun _ ih o => Mo.rec (motive := fun _ => Kn → ℕ → LZ → ℕ → RZ → Fi) gL gS gR gP gU o ih) n

def moB : Mo → Mo → Bool
  | .L, .L => true | .S, .S => true | .R, .R => true | .P, .P => true | .U, .U => true | _, _ => false

/-- all pending strides carried out, compared with `S` -/
noncomputable def eqZ : ℕ → RZ → RZ → Bool
  | 0, _, _ => false
  | n + 1, R, S =>
    match R, S with
    | .nil, .nil => true
    | .D r t, .D r' t' => bif Nat.beq r r' then eqZ n t t' else false
    | .C r t, .C r' t' => bif Nat.beq r r' then eqZ n t t' else false
    | .P r t, .P r' t' => bif Nat.beq r r' then eqZ n t t' else false
    | .W r t, .W r' t' => bif Nat.beq r r' then eqZ n t t' else false
    | .G c r t, .G c' r' t' => bif Nat.beq c c' && Nat.beq r r' then eqZ n t t' else false
    | .E m _ r t, S => (match strZ t BZ r m r (fun r t => .at .L 0 .nil r t) .fail with
        | .at _ _ _ r t => (match S with | .D r' t' => bif Nat.beq r r' then eqZ n t t' else false | _ => false)
        | .fail => false)
    | _, _ => false

noncomputable def zchk (n : ℕ) (o : Mo) (a : ℕ) (L : LZ) (m : ℕ) (R : RZ) (o' : Mo) (a' : ℕ) (L' : LZ) (m' : ℕ) (R' : RZ) : Bool :=
  match zrun n o a L m R with
  | .fail => false
  | .at o1 a1 L1 m1 R1 => moB o1 o' && Nat.beq a1 a' && Nat.beq m1 m' &&
      (match unpZ L' L1 with | none => false | some _ => true) && eqZ 5000 R1 R'

end BB5.Sk1

/- Soundness of that form, by translation to the half tapes above. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

variable {tb : Program 5} {e : Env} {ω : List ℕ}

/-- the blocks `D x^a` for the numbers `a` of a list, then `t` -/
def chR : List ℕ → RT → RT
  | [], t => t
  | a :: w, t => .D (.x a (chR w t))

/-- the same blocks behind the head, the last one nearest -/
def chL : List ℕ → LT → LT
  | [], t => t
  | a :: w, t => chL w (.x a (.D t))

def WR : List ℕ → HT → HT
  | [], X => X
  | a :: w, X => app Dr (xs a (WR w X))

def WL : List ℕ → HT → HT
  | [], Y => Y
  | a :: w, Y => WL w (xs a (app Dl Y))

theorem wf_ch {w : List ℕ} {t : RT} : wf tb e (chR w t) ↔ wf tb e t := by
  induction w with
  | nil => exact Iff.rfl
  | cons a w ih => exact ih

theorem ok_ch {w : List ℕ} {t : RT} : ∀ {s n : ℕ}, ok tb e (chR w (.D t)) s n ↔ ok tb e t 0 n := by
  induction w with
  | nil => intro s n; exact Iff.rfl
  | cons a w ih => intro s n; exact ih

theorem den_ch {w : List ℕ} {t : RT} : ∀ {s n : ℕ}, den e (chR w (.D t)) s n = xs s (WR w (app Dr (den e t 0 n))) := by
  induction w with
  | nil => intro s n; rfl
  | cons a w ih =>
    intro s n
    change xs s (app Dr (den e (chR w (.D t)) (0 + a) n)) = _
    rw [ih, Nat.zero_add]; rfl

theorem denL_ch {V : ℕ} {l : HT} {w : List ℕ} : ∀ {t : LT}, denL V l (chL w t) = WL w (denL V l t) := by
  induction w with
  | nil => intro t; rfl
  | cons a w ih => intro t; exact ih

theorem r_W (hT : Code tb T1) (w : List ℕ) : ∀ Y Z : HT, Rc tb (cf false Y (WR w Z)) (cf false (WL w Y) Z) := by
  induction w with
  | nil => intro Y Z; exact Rc.refl _
  | cons a w ih => intro Y Z; exact ((r_D hT _ _).trans (r_xs hT _ _ _)).trans (ih _ Z)

theorem l_W (hT : Code tb T1) (w : List ℕ) : ∀ Y Z : HT, Rc tb (cf true (WL w Y) Z) (cf true Y (WR w Z)) := by
  induction w with
  | nil => intro Y Z; exact Rc.refl _
  | cons a w ih => intro Y Z; exact (ih _ Z).trans ((l_xs hT _ _ _).trans (l_D hT _ _))

/-- the right half tape without the run in front of it -/
def bR (ω : List ℕ) : RZ → RT
  | .nil => .nil
  | .D r t => .D (.x r (bR ω t))
  | .C r t => .C (.x r (bR ω t))
  | .P r t => .P (mkx r (bR ω t))
  | .G c r t => .G c (.x r (bR ω t))
  | .E m k r t => .D (.pend m k (.x r (bR ω t)))
  | .W r t => chR ω (.D (.x r (bR ω t)))

def dR (e : Env) (ω : List ℕ) (R : RZ) : HT := den e (bR ω R) 0 0

def tL (ω : List ℕ) : LZ → LT
  | .nil => .nil
  | .rest => .rest
  | .D r t => .D (.x r (tL ω t))
  | .C0 r t => .C0 (.x r (tL ω t))
  | .C1 r t => .C1 (.x r (tL ω t))
  | .C2 r t => .C2 (.x r (tL ω t))
  | .C3 r t => .C3 (.x r (tL ω t))
  | .P r t => .P (.x r (tL ω t))
  | .Q .F0 r t => .F0 (.x r (tL ω t))
  | .Q .F1 r t => .F1 (.x r (tL ω t))
  | .Q .F2 r t => .F2 (.x r (tL ω t))
  | .Q .F3 r t => .F3 (.x r (tL ω t))
  | .Q .G0 r t => .G0 (.x r (tL ω t))
  | .Q .G1 r t => .G1 (.x r (tL ω t))
  | .Q .G2 r t => .G2 (.x r (tL ω t))
  | .Q (.F c) r t => .F c (.x r (tL ω t))
  | .Q (.G c) r t => .G c (.x r (tL ω t))
  | .Q (.H c) r t => .H c (.x r (tL ω t))
  | .Q .W r t => .D (chL ω (.x r (tL ω t)))

def dL (e : Env) (ω : List ℕ) (L : LZ) : HT := denL e.V e.l (tL ω L)

theorem dR_nil : dR e ω .nil = bl := rfl
theorem dR_D (r : ℕ) (t : RZ) : dR e ω (.D r t) = app Dr (xs r (dR e ω t)) := by
  change app Dr (den e (.x r (bR ω t)) 0 0) = _; rw [den_x]; rfl
theorem dR_C (r : ℕ) (t : RZ) : dR e ω (.C r t) = app C3 (xs r (dR e ω t)) := by
  change app C3 (den e (.x r (bR ω t)) 0 0) = _; rw [den_x]; rfl
theorem dR_P (r : ℕ) (t : RZ) : dR e ω (.P r t) = app Pw (xs r (dR e ω t)) := by
  change app Pw (den e (mkx r (bR ω t)) 0 0) = _; rw [den_mkx]; rfl
theorem dR_G (c r : ℕ) (t : RZ) : dR e ω (.G c r t) = Gr^[c] (xs r (dR e ω t)) := by
  change den e (.G c (.x r (bR ω t))) 0 0 = _; rw [den_G, den_x]; rfl
theorem dR_E (m k r : ℕ) (t : RZ) : dR e ω (.E m k r t) = app Dr (den e (bR ω t) r m) := by
  change app Dr (den e (.pend m k (.x r (bR ω t))) 0 0) = _
  rw [den_pend]
  change app Dr (den e (bR ω t) (0 + r) m) = _
  rw [Nat.zero_add]

theorem dR_W (r : ℕ) (t : RZ) : dR e ω (.W r t) = WR ω (app Dr (xs r (dR e ω t))) := by
  change den e (chR ω (.D (.x r (bR ω t)))) 0 0 = _
  rw [den_ch, den_x, xs_zero]; rfl
theorem dL_W (r : ℕ) (t : LZ) : dL e ω (.Q .W r t) = app Dl (WL ω (xs r (dL e ω t))) := by
  change app Dl (denL e.V e.l (chL ω (.x r (tL ω t)))) = _
  rw [denL_ch]; rfl

/-- the configuration of a state -/
def cz (e : Env) (ω : List ℕ) : Mo → ℕ → LZ → ℕ → RZ → Late.HT → DC
  | .L, _, L, m, R => cf true (dL e ω L) (xs m (dR e ω R))
  | .P, a, L, _, R => cf false (xs a (dL e ω L)) (app Pw (dR e ω R))
  | _, a, L, m, R => cf false (xs a (dL e ω L)) (xs m (dR e ω R))

def GZ (tb : Program 5) (e : Env) (ω : List ℕ) (c : Late.HT → DC) : Fi → Prop
  | .fail => True
  | .at o a L m R => wf tb e (bR ω R) ∧ Rc tb c (cz e ω o a L m R)

theorem GZ.trans {c c' : Late.HT → DC} {s : Fi} (h : Rc tb c c') (h' : GZ tb e ω c' s) : GZ tb e ω c s := by
  cases s with
  | fail => trivial
  | «at» o a L m R => exact ⟨h'.1, h.trans h'.2⟩

/-- a continuation that is right for all states -/
def HK (tb : Program 5) (e : Env) (ω : List ℕ) (ih : Kn) : Prop := ∀ o a L m R, wf tb e (bR ω R) → GZ tb e ω (cz e ω o a L m R) (ih o a L m R)

theorem capZ_ok {t : RZ} : ∀ {s : ℕ} {g : Bool}, wf tb e (bR ω t) → ∀ n ≤ capZ t s g,
    ok tb e (bR ω t) (s + (bif g then n / 2 - 2 else 0)) n := by
  induction t with
  | nil => intro s g _ n h; exact Nat.le_zero.mp h
  | D r t ih =>
    intro s g hw n h
    have := ih (s := r) (g := false) hw n h
    change ok tb e (bR ω t) (0 + r) n
    rwa [Nat.zero_add]
  | C r t ih =>
    intro s g hw n h
    have h1 := mn_le (Bool.rec s (Nat.sub (Nat.mul 2 s) 4) g) (Nat.div (capZ t r true) 4)
    have h2 : n ≤ capZ t r true / 4 := le_trans h h1.2
    have h3 : n ≤ (Bool.rec s (Nat.sub (Nat.mul 2 s) 4) g : ℕ) := le_trans h h1.1
    refine ⟨?_, ?_⟩
    · cases g
      · exact h3
      · have h3 : n ≤ 2 * s - 4 := h3
        change n ≤ s + (n / 2 - 2)
        omega
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · exact Or.inl h0
      · right
        have := ih (s := r) (g := true) hw (4 * n) (by omega)
        change ok tb e (bR ω t) (2 * (n - 1) + r) (4 * n)
        rwa [cond_true, show r + (4 * n / 2 - 2) = 2 * (n - 1) + r by omega] at this
  | P r t ih =>
    intro s g _ n h
    cases t with
    | nil =>
      cases r with
      | zero => exact Or.inr rfl
      | succ r => exact Or.inl (Nat.le_zero.mp h)
    | _ => exact Or.inl (Nat.le_zero.mp h)
  | G c r t ih =>
    intro s g hw n h
    have := ih (s := r) (g := false) hw n h
    change ok tb e (bR ω t) (0 + r) n
    rwa [Nat.zero_add]
  | E m k r t ih =>
    intro s g hw n h
    have h : n ≤ k - m := h
    have h1 := hw.1
    exact ⟨ok_mono hw.2.1 hw.1 (by omega), Or.inr (ok_mono hw.2.1 (by omega) (by omega))⟩
  | W r t ih =>
    intro s g hw n h
    have := ih (s := r) (g := false) ((wf_ch (t := .D (.x r (bR ω t)))).mp hw) n h
    refine ok_ch.mpr ?_
    change ok tb e (bR ω t) (0 + r) n
    rwa [Nat.zero_add]

/-- The result `s' t'` of `n` strides on `x^s t`, with `a` more words in front, is passed to `k`. -/
theorem strZ_gen {Q : Fi → Prop} {t : RZ} : ∀ {b s n o a : ℕ} {k : Ck} {z : Fi}, wf tb e (bR ω t) → o = s + a →
    Q z → (∀ s' t', wf tb e (bR ω t') → ok tb e (bR ω t) s n → xs s' (dR e ω t') = xs a (den e (bR ω t) s n) →
      Q (k s' t')) → Q (strZ t b s n o k z) := by
  induction t with
  | nil => intro b s n o a k z _ _ hz _; exact hz
  | D r t ih =>
    intro b s n o a k z hw ho hz hk
    have fin : ∀ X : HT, xs o X = xs a (xs s X) := fun X => by rw [ho, Nat.add_comm, xs_add]
    cases b with
    | zero =>
      change Q (zCut r t n o k z)
      unfold zCut
      simp only [frc_eq]
      cases hc : Nat.ble n (capZ t r false)
      · exact hz
      · have hn := Nat.ble_eq.mp hc
        have h0 : ∀ i ≤ capZ t r false, ok tb e (.x r (bR ω t)) 0 i := fun i hi => by
          have := capZ_ok (t := t) (s := r) (g := false) hw i hi
          change ok tb e (bR ω t) (0 + r) i
          rwa [Nat.zero_add]
        refine hk o (.E n (capZ t r false) r t) ⟨hn, h0 _ le_rfl, hw⟩ (h0 n hn) ?_
        rw [dR_E, fin]
        change _ = xs a (xs s (app Dr (den e (bR ω t) (0 + r) n)))
        rw [Nat.zero_add]
    | succ b =>
      change Q (strZ t b r n r (fun r t => k o (.D r t)) z)
      refine ih (a := 0) hw rfl hz fun s' t' h1 h2 h3 => hk o (.D s' t') h1 ?_ ?_
      · change ok tb e (bR ω t) (0 + r) n; rwa [Nat.zero_add]
      · rw [dR_D, h3, fin]
        change _ = xs a (xs s (app Dr (den e (bR ω t) (0 + r) n)))
        rw [Nat.zero_add]; rfl
  | C r t ih =>
    intro b s n o a k z hw ho hz hk
    change Q (Bool.rec z (Nat.rec z (fun j _ => frc (Nat.add r (Nat.mul 2 j)) fun s =>
      strZ t b s (Nat.mul 4 (Nat.succ j)) (Nat.add s 2) (fun r t => frc (Nat.sub o n) fun o => k o (.C r t)) z) n) (Nat.ble n s))
    cases hc : Nat.ble n s
    · exact hz
    · have hn := Nat.ble_eq.mp hc
      cases n with
      | zero => exact hz
      | succ j =>
        simp only [frc_eq]
        refine ih (a := 2) hw rfl hz fun s' t' h1 h2 h3 => hk _ (.C s' t') h1 ⟨hn, Or.inr ?_⟩ ?_
        · change ok tb e (bR ω t) (2 * (j + 1 - 1) + r) (4 * (j + 1))
          rwa [show 2 * (j + 1 - 1) + r = r + 2 * j by omega]
        · rw [dR_C, h3]
          have h4 := den_shift (s := 2) h2
          rw [← h4]
          change xs (o - (j + 1)) (app C3 (den e (bR ω t) (r + 2 * j + 2) (4 * (j + 1)))) =
            xs a (xs (s - (j + 1)) (app C3 (den e (bR ω t) (2 * (j + 1) + r) (4 * (j + 1)))))
          rw [← xs_add, show a + (s - (j + 1)) = o - (j + 1) by omega, show 2 * (j + 1) + r = r + 2 * j + 2 by omega]
  | P r t ih =>
    intro b s n o a k z hw ho hz hk
    cases t with
    | nil =>
      cases r with
      | zero =>
        refine hk o (.P 0 .nil) trivial (Or.inr rfl) ?_
        rw [ho, Nat.add_comm, xs_add]; rfl
      | succ r => exact hz
    | _ => exact hz
  | G g r t ih =>
    intro b s n o a k z hw ho hz hk
    change Q (strZ t b r n r (fun r t => k o (.G g r t)) z)
    refine ih (a := 0) hw rfl hz fun s' t' h1 h2 h3 => hk o (.G g s' t') h1 ?_ ?_
    · change ok tb e (bR ω t) (0 + r) n; rwa [Nat.zero_add]
    · rw [dR_G, h3, ho, Nat.add_comm, xs_add]
      change _ = xs a (xs s (Gr^[g] (den e (bR ω t) (0 + r) n)))
      rw [Nat.zero_add, xs_zero]
  | E m c' r t ih =>
    intro b s n o a k z hw ho hz hk
    change Q (frc (Nat.add m n) fun m => Bool.rec z (k o (.E m c' r t)) (Nat.ble m c'))
    rw [frc_eq]
    cases hc : Nat.ble (Nat.add m n) c'
    · exact hz
    · have hn : m + n ≤ c' := Nat.ble_eq.mp hc
      have hm := hw.1
      have hm0 : ok tb e (.x r (bR ω t)) 0 m := ok_mono hw.2.1 hm (by omega)
      refine hk o (.E (m + n) c' r t) ⟨hn, hw.2⟩ ⟨hm0, Or.inr (ok_mono hw.2.1 hn (by omega))⟩ ?_
      rw [dR_E, ho, Nat.add_comm s a, xs_add]
      change _ = xs a (xs s (app Dr (den e (.pend m c' (.x r (bR ω t))) 0 n)))
      simp only [den]
      rw [Nat.zero_add]
      by_cases h0 : n = 0
      · rw [if_pos h0, h0, xs_zero]; rfl
      · rw [if_neg h0]
  | W r t ih =>
    intro b s n o a k z hw ho hz hk
    change Q (strZ t b r n r (fun r t => k o (.W r t)) z)
    refine ih (a := 0) ((wf_ch (t := .D (.x r (bR ω t)))).mp hw) rfl hz fun s' t' h1 h2 h3 => hk o (.W s' t') (wf_ch.mpr h1) (ok_ch.mpr ?_) ?_
    · change ok tb e (bR ω t) (0 + r) n; rwa [Nat.zero_add]
    · rw [dR_W, h3, ho, Nat.add_comm, xs_add]
      change _ = xs a (den e (chR ω (.D (.x r (bR ω t)))) s n)
      rw [den_ch]
      change _ = xs a (xs s (WR ω (app Dr (den e (bR ω t) (0 + r) n))))
      rw [Nat.zero_add, xs_zero]

theorem strZ_good {c : Late.HT → DC} {t : RZ} {b s n o a : ℕ} {k : Ck} {z : Fi} (hw : wf tb e (bR ω t)) (ho : o = s + a)
    (hz : GZ tb e ω c z) (hk : ∀ s' t', wf tb e (bR ω t') → ok tb e (bR ω t) s n → xs s' (dR e ω t') = xs a (den e (bR ω t) s n) →
      GZ tb e ω c (k s' t')) : GZ tb e ω c (strZ t b s n o k z) := strZ_gen (Q := GZ tb e ω c) hw ho hz hk

theorem chainZ (hT : Code tb T1) {t : RZ} {m n : ℕ} (h : ok tb e (bR ω t) m n) : Chain tb (fun i => den e (bR ω t) m i) n :=
  fun _ hi => stride hT (ok_mono h hi (by omega))

theorem dR_run (m : ℕ) (R : RZ) : den e (bR ω R) m 0 = xs m (dR e ω R) := den_zero

def gz (b c d f : ℕ) (t : RZ) : RZ := .D b (.D c (.D d (.D f t)))

theorem dR_gz (a b c d f : ℕ) (t : RZ) (Y : HT) (h : dR e ω t = app Dr Y) :
    app xw (xs a (dR e ω (gz b c d f t))) = Gr5 (a + 1) b c d f Y := by
  unfold gz
  simp only [dR_D, h]
  rfl

theorem unxZ_good {c : Late.HT → DC} {r : ℕ} {t : RZ} {k : Ck} (hw : wf tb e (bR ω t))
    (hk : ∀ q t', wf tb e (bR ω t') → xs r (dR e ω t) = app xw (xs q (dR e ω t')) → GZ tb e ω c (k q t')) :
    GZ tb e ω c (unxZ r t k) := by
  cases r with
  | succ j => exact hk j t hw rfl
  | zero =>
    cases t with
    | G g r t =>
      cases g with
      | zero => trivial
      | succ g =>
        have key : ∀ T : RZ, wf tb e (bR ω T) → dR e ω T = app Dr (Gr^[g] (xs r (dR e ω t))) →
            GZ tb e ω c (k 299 (gz 30826 72142 3076 1538 T)) := by
          intro T h1 h2
          refine hk 299 _ h1 ?_
          rw [dR_gz 299 30826 72142 3076 1538 T _ h2, xs_zero, dR_G, Function.iterate_succ_apply']
          rfl
        cases g with
        | zero => exact key (.D r t) hw (dR_D _ _)
        | succ g => exact key (.D 0 (.G (g + 1) r t)) hw (by rw [dR_D, dR_G, xs_zero])
    | _ => trivial

section Modes

variable (hT : Code tb T1) {ih : Kn} (H : HK tb e ω ih)
include hT H

theorem gL_good {L : LZ} : ∀ {a m : ℕ} {R : RZ}, wf tb e (bR ω R) → GZ tb e ω (cf true (dL e ω L) (xs m (dR e ω R))) (gL ih a L m R) := by
  -- leaving a token and the run beyond it
  have go : ∀ {Y Z : HT} (r : ℕ) (l : HT), Rc tb (cf true Y Z) (cf true (xs r l) Y) → True := fun _ _ _ => trivial
  clear go
  induction L with
  | nil =>
    intro a m R hw
    cases m with
    | succ m => trivial
    | zero =>
      cases R with
      | C r t =>
        refine unxZ_good (r := r) (t := t) hw fun q t' h1 h2 => ?_
        refine GZ.trans ?_ (H .P q (.D 0 (.C1 0 .nil)) 0 t' h1)
        rw [dR_C, h2, xs_zero]
        exact (l_L hT _).trans (r_Pxs hT _ _ _)
      | _ => trivial
  | rest => intro a m R hw; trivial
  | D r t rec =>
    intro a m R hw
    refine GZ.trans ?_ (rec (a := a) (m := r) (R := .D m R) hw)
    rw [dR_D]
    exact (l_D hT _ _).trans (l_xs hT _ _ _)
  | C3 r t rec =>
    intro a m R hw
    refine GZ.trans ?_ (rec (a := a) (m := r) (R := .C m R) hw)
    rw [dR_C]
    exact (l_C3 hT _ _).trans (l_xs hT _ _ _)
  | P r t rec =>
    intro a m R hw
    refine GZ.trans ?_ (rec (a := a) (m := r) (R := .P m R) (wf_mkx.mpr hw))
    rw [dR_P]
    exact (l_P hT _ _).trans (l_xs hT _ _ _)
  | C0 r t rec =>
    intro a m R hw
    refine strZ_good (a := 0) hw rfl ?_ fun s' t' h1 h2 h3 => ?_
    · exact GZ.trans (l_C0 hT _ _) (H .S 1 (.C1 r t) m R hw)
    · refine GZ.trans ?_ (rec (a := a) (m := r) (R := .C (s' + 2) t') h1)
      have ch := chainZ hT h2
      rw [dR_C, Nat.add_comm s' 2, xs_add, h3, xs_zero, ← dR_run]
      exact (c0_pass hT (ch 0 (by omega)) (ch 1 (by omega)) (ch 2 (by omega)) _).trans (l_xs hT _ _ _)
  | C1 r t rec =>
    intro a m R hw
    refine strZ_good (a := 0) hw rfl ?_ fun s' t' h1 h2 h3 => ?_
    · exact GZ.trans (l_C1 hT _ _) (H .S 0 (.C2 r t) m R hw)
    · refine GZ.trans ?_ (rec (a := a) (m := r) (R := .C (s' + 1) t') h1)
      have ch := chainZ hT h2
      rw [dR_C, Nat.add_comm s' 1, xs_add, h3, xs_zero, ← dR_run]
      exact (c1_pass hT (ch 0 (by omega)) (ch 1 (by omega)) _).trans (l_xs hT _ _ _)
  | C2 r t rec =>
    intro a m R hw
    refine strZ_good (a := 0) hw rfl ?_ fun s' t' h1 h2 h3 => ?_
    · exact GZ.trans (l_C2 hT _ _) (H .R 1 (.C3 r t) m R hw)
    · refine GZ.trans ?_ (rec (a := a) (m := r) (R := .C (s' + 1) t') h1)
      have ch := chainZ hT h2
      rw [dR_C, Nat.add_comm s' 1, xs_add, h3, xs_zero, ← dR_run]
      exact (c2_pass hT (ch 0 (by omega)) _).trans (l_xs hT _ _ _)
  | Q w r t rec =>
    intro a m R hw
    cases w with
    | F0 => exact GZ.trans (l_F0 hT _ _) (H .S 1 (.Q .F1 r t) m R hw)
    | F1 => exact GZ.trans (l_F1 hT _ _) (H .S 0 (.Q .F2 r t) m R hw)
    | F2 => exact GZ.trans (l_F2 hT _ _) (H .S 1 (.Q .F3 r t) m R hw)
    | F3 =>
      cases r with
      | zero => trivial
      | succ j => exact GZ.trans (l_F3 hT _ _) (H .S 0 (.D 0 (.C1 0 (.P j t))) m R hw)
    | G0 => exact GZ.trans (l_G0 hT _ _) (H .S 1 (.Q .G1 r t) m R hw)
    | G1 => exact GZ.trans (l_G1 hT _ _) (H .S 0 (.Q .G2 r t) m R hw)
    | G2 => exact GZ.trans (l_G2 hT _ _) (H .S 1 (.D 0 (.P r t)) m R hw)
    | F c => trivial
    | H c => trivial
    | G c =>
      refine GZ.trans ?_ (rec (a := a) (m := r) (R := .G c m R) hw)
      rw [dR_G]
      exact (l_G hT _ _ _).trans (l_xs hT _ _ _)
    | W =>
      refine GZ.trans ?_ (rec (a := a) (m := r) (R := .W m R) (wf_ch.mpr hw))
      rw [dR_W, dL_W]
      exact (l_D hT _ _).trans ((l_W hT _ _ _).trans (l_xs hT _ _ _))

theorem gS_good {a : ℕ} {L : LZ} {m : ℕ} {R : RZ} (hw : wf tb e (bR ω R)) :
    GZ tb e ω (cf false (xs a (dL e ω L)) (xs m (dR e ω R))) (gS ih a L m R) := by
  refine strZ_good (a := 0) hw rfl (H .R a L m R hw) fun s' t' h1 h2 h3 => ?_
  rw [frc_eq]
  refine GZ.trans ?_ (H .L 0 L (a + s') t' h1)
  change Rc tb _ (cf true (dL e ω L) (xs (a + s') (dR e ω t')))
  rw [xs_add, h3, xs_zero, ← dR_run]
  exact (stride hT h2 _).trans (l_xs hT _ _ _)

theorem gR_sweep {R : RZ} : ∀ {v : ℕ} {L : LZ}, wf tb e (bR ω R) →
    GZ tb e ω (cf false (xs v (dL e ω L)) (dR e ω R)) (gR ih v L 0 R) := by
  have e0 : ∀ (v : ℕ) (L : LZ) (R : RZ), gR ih v L 0 R = gR ih 0 L v R := fun v L R => by
    unfold gR; rw [frc_eq, frc_eq, Nat.add_eq, Nat.add_eq, Nat.zero_add, Nat.add_zero]
  induction R with
  | nil =>
    intro v L hw
    unfold gR
    rw [frc_eq]
    cases v with
    | succ j =>
      refine GZ.trans ?_ (H .L 0 L j (.C 1 (.P 0 .nil)) trivial)
      change Rc tb _ (cf true (dL e ω L) (xs j (dR e ω (.C 1 (.P 0 .nil)))))
      rw [dR_C, dR_P, dR_nil, xs_zero, xs_succ]
      exact (r_xR hT _).trans (l_xs hT _ _ _)
    | zero =>
      cases L with
      | D r t =>
        refine GZ.trans ?_ (H .L 0 t (r + 1) .nil trivial)
        change Rc tb (cf false (xs 0 (app Dl (xs r (dL e ω t)))) bl) (cf true (dL e ω t) (xs (r + 1) bl))
        rw [xs_zero, xs_succ']
        exact (r_DR hT _).trans (l_xs hT _ _ _)
      | _ => trivial
  | D r t rec =>
    intro v L hw
    have h := rec (v := r) (L := .D v L) hw
    unfold gR at h ⊢
    rw [frc_eq] at h ⊢
    refine GZ.trans ?_ h
    rw [dR_D]
    exact (r_D hT _ _).trans (r_xs hT _ _ _)
  | G c r t rec =>
    intro v L hw
    have h := rec (v := r) (L := .Q (.G c) v L) hw
    unfold gR at h ⊢
    rw [frc_eq] at h ⊢
    refine GZ.trans ?_ h
    rw [dR_G]
    exact (r_G hT _ _ _).trans (r_xs hT _ _ _)
  | W r t rec =>
    intro v L hw
    have h := rec (v := r) (L := .Q .W v L) ((wf_ch (t := .D (.x r (bR ω t)))).mp hw)
    unfold gR at h ⊢
    rw [frc_eq] at h ⊢
    refine GZ.trans ?_ h
    rw [dR_W, dL_W]
    exact (r_W hT _ _ _).trans ((r_D hT _ _).trans (r_xs hT _ _ _))
  | P r t =>
    intro v L hw
    unfold gR
    rw [frc_eq]
    change GZ tb e ω _ (frc (Nat.add (v + 0) r) fun v => ih .P v L 0 t)
    rw [frc_eq]
    refine GZ.trans ?_ (H .P (v + r) L 0 t (wf_mkx.mp hw))
    change Rc tb _ (cf false (xs (v + r) (dL e ω L)) (app Pw (dR e ω t)))
    rw [dR_P, Nat.add_comm, xs_add]
    exact r_Pxs hT _ _ _
  | C r t =>
    intro v L hw
    unfold gR
    rw [frc_eq]
    rw [dR_C]
    cases v with
    | succ j => exact GZ.trans (r_xC hT _ _) (H .S 0 (.C0 j L) r t hw)
    | zero =>
      cases L with
      | D l L => exact GZ.trans (r_DC hT _ _) (H .S 1 (.P l L) r t hw)
      | C0 l L => exact GZ.trans (r_C0C hT _ _) (H .S 0 (.Q .G0 l L) r t hw)
      | C2 l L => exact GZ.trans (r_C2C hT _ _) (H .S 0 (.Q .F0 l L) r t hw)
      | _ => trivial
  | E m k r t =>
    intro v L hw
    unfold gR
    rw [frc_eq]
    refine strZ_good (t := t) (a := 0) hw.2.2 rfl trivial fun s' t' h1 h2 h3 => ?_
    refine GZ.trans ?_ (H .R s' (.D v L) 0 t' h1)
    rw [dR_E, show den e (bR ω t) r m = xs s' (dR e ω t') from h3.symm]
    exact (r_D hT _ _).trans (r_xs hT _ _ _)

theorem gR_good {a : ℕ} {L : LZ} {m : ℕ} {R : RZ} (hw : wf tb e (bR ω R)) :
    GZ tb e ω (cf false (xs a (dL e ω L)) (xs m (dR e ω R))) (gR ih a L m R) := by
  have h := gR_sweep hT H (v := a + m) (L := L) hw
  have e1 : gR ih (a + m) L 0 R = gR ih a L m R := by unfold gR; rw [frc_eq, frc_eq]; rfl
  rw [e1] at h
  refine GZ.trans ?_ h
  rw [Nat.add_comm, xs_add]
  exact r_xs hT _ _ _

theorem pD_good {r : ℕ} {t : RZ} {a : ℕ} {L : LZ} (hw : wf tb e (bR ω t)) :
    GZ tb e ω (cf false (xs a (dL e ω L)) (app Pw (app Dr (xs r (dR e ω t))))) (pD r t a L ih) := by
  -- `P D D x`
  have dd : ∀ (r : ℕ) (t : RZ), wf tb e (bR ω t) → GZ tb e ω (cf false (xs a (dL e ω L)) (app Pw (app Dr (app Dr (xs r (dR e ω t))))))
      (unxZ r t fun q t => ih .S 0 (.D 0 (.C1 0 (.C2 a L))) q t) := by
    intro r t hw
    refine unxZ_good hw fun q t' h1 h2 => ?_
    refine GZ.trans ?_ (H .S 0 (.D 0 (.C1 0 (.C2 a L))) q t' h1)
    rw [h2]
    exact r_PDDx hT _ _
  cases r with
  | succ j =>
    refine GZ.trans ?_ (H .P j (.D 0 (.C1 a L)) 0 t hw)
    rw [xs_succ]
    exact (r_PDx hT _ _).trans (r_Pxs hT _ _ _)
  | zero =>
    rw [xs_zero]
    cases t with
    | nil => trivial
    | D r t => rw [dR_D]; exact dd r t hw
    | C r t =>
      rw [dR_C]
      refine unxZ_good (r := r) (t := t) hw fun q t' h1 h2 => ?_
      refine GZ.trans ?_ (H .P q (.D 0 (.Q .G1 a L)) 0 t' h1)
      rw [h2]
      exact (r_PDCx hT _ _).trans (r_Pxs hT _ _ _)
    | P r t =>
      rw [dR_P]
      exact GZ.trans (r_PDP hT _ _) (H .U 0 (.D 0 (.C1 a L)) r t (wf_mkx.mp hw))
    | G c r t =>
      refine GZ.trans ?_ (H .P 0 (.Q (.H c) a L) 0 (.D r t) hw)
      change Rc tb _ (cf false (xs 0 (Hl^[c] (xs a (dL e ω L)))) (app Pw (dR e ω (.D r t))))
      rw [dR_G, dR_D, xs_zero]
      exact r_PDG hT _ _ _
    | E m k r t =>
      refine strZ_good (t := t) (a := 0) hw.2.2 rfl trivial fun s' t' h1 h2 h3 => ?_
      rw [dR_E, show den e (bR ω t) r m = xs s' (dR e ω t') from h3.symm]
      exact dd s' t' h1
    | W r t => trivial

theorem gP_good {a : ℕ} {L : LZ} {m : ℕ} {R : RZ} (hw : wf tb e (bR ω R)) :
    GZ tb e ω (cf false (xs a (dL e ω L)) (app Pw (dR e ω R))) (gP ih a L m R) := by
  cases R with
  | nil =>
    refine GZ.trans ?_ (H .L 0 L a (.P 0 .nil) trivial)
    change Rc tb _ (cf true (dL e ω L) (xs a (dR e ω (.P 0 .nil))))
    rw [dR_P, dR_nil, xs_zero]
    exact (r_PR hT _).trans (l_xs hT _ _ _)
  | D r t => rw [dR_D]; exact pD_good hT H hw
  | C r t =>
    rw [dR_C]
    refine unxZ_good (r := r) (t := t) hw fun q t' h1 h2 => ?_
    refine GZ.trans ?_ (H .L 0 L a (.P 0 (.D 0 (.P q t'))) (show wf tb e (mkx q (bR ω t')) from wf_mkx.mpr h1))
    change Rc tb _ (cf true (dL e ω L) (xs a (dR e ω (.P 0 (.D 0 (.P q t'))))))
    rw [h2, dR_P, dR_D, dR_P, xs_zero, xs_zero]
    exact (r_PCx hT _ _).trans (l_xs hT _ _ _)
  | P r t =>
    refine GZ.trans ?_ (H .S (a + 1) L r t (wf_mkx.mp hw))
    rw [dR_P]
    exact r_PP hT _ _
  | G c r t => trivial
  | W r t => trivial
  | E k c r t =>
    refine strZ_good (t := t) (a := 0) hw.2.2 rfl trivial fun s' t' h1 h2 h3 => ?_
    rw [dR_E, show den e (bR ω t) r k = xs s' (dR e ω t') from h3.symm]
    exact pD_good hT H h1

end Modes

end BB5.Sk1

/- Stretches of the run, and the certificate from a chain of checked stretches. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

variable {tb : Program 5} {ω : List ℕ}

theorem eqRr_eq {w w' : Rr} (h : eqRr w w' = true) : w = w' := by
  cases w <;> cases w' <;> first | rfl | (simp only [eqRr, beq_iff] at h; rw [h]) | simp [eqRr] at h

theorem unpZ_ok {V : ℕ} {l : HT} : ∀ {p t t' : LZ}, unpZ p t = some t' →
    denL V l (tL ω t) = denL V (denL V l (tL ω t')) (tL ω p) := by
  intro p
  have key : ∀ {r r' : ℕ} {x : Option LZ} {t' : LZ}, (bif Nat.beq r r' then x else none) = some t' → r = r' ∧ x = some t' := by
    intro r r' x t' h
    cases hc : Nat.beq r r'
    · rw [hc] at h; cases h
    · rw [hc] at h; exact ⟨beq_iff.mp hc, h⟩
  induction p with
  | rest =>
    intro t t' h
    have : t = t' := by cases t <;> simpa [unpZ] using h
    rw [this]; rfl
  | nil => intro t t' h; cases t with
    | nil => rfl
    | _ => simp [unpZ] at h
  | Q w r p ih => intro t t' h; cases t with
    | Q w' r' t =>
      have h2 : (bif eqRr w w' && Nat.beq r r' then unpZ p t else none) = some t' := h
      cases hc : (eqRr w w' && Nat.beq r r')
      · rw [hc] at h2; cases h2
      · rw [hc, cond_true] at h2
        rw [Bool.and_eq_true, beq_iff] at hc
        rw [← eqRr_eq hc.1, ← hc.2]
        cases w <;> simp only [tL, denL, denL_ch] <;> rw [ih h2]
    | _ => simp [unpZ] at h
  | D r p ih => intro t t' h; cases t with
    | D r' t => obtain ⟨h1, h2⟩ := key (x := unpZ p t) h; simp only [tL, denL]; rw [h1, ih h2]
    | _ => simp [unpZ] at h
  | C0 r p ih => intro t t' h; cases t with
    | C0 r' t => obtain ⟨h1, h2⟩ := key (x := unpZ p t) h; simp only [tL, denL]; rw [h1, ih h2]
    | _ => simp [unpZ] at h
  | C1 r p ih => intro t t' h; cases t with
    | C1 r' t => obtain ⟨h1, h2⟩ := key (x := unpZ p t) h; simp only [tL, denL]; rw [h1, ih h2]
    | _ => simp [unpZ] at h
  | C2 r p ih => intro t t' h; cases t with
    | C2 r' t => obtain ⟨h1, h2⟩ := key (x := unpZ p t) h; simp only [tL, denL]; rw [h1, ih h2]
    | _ => simp [unpZ] at h
  | C3 r p ih => intro t t' h; cases t with
    | C3 r' t => obtain ⟨h1, h2⟩ := key (x := unpZ p t) h; simp only [tL, denL]; rw [h1, ih h2]
    | _ => simp [unpZ] at h
  | P r p ih => intro t t' h; cases t with
    | P r' t => obtain ⟨h1, h2⟩ := key (x := unpZ p t) h; simp only [tL, denL]; rw [h1, ih h2]
    | _ => simp [unpZ] at h

section Uni

variable {e : Env}

theorem dL_D (r : ℕ) (t : LZ) : dL e ω (.D r t) = app Dl (xs r (dL e ω t)) := rfl
theorem dL_C1 (r : ℕ) (t : LZ) : dL e ω (.C1 r t) = app C1 (xs r (dL e ω t)) := rfl

/-- without empty runs -/
def drop0 : LT → LT
  | .nil => .nil
  | .rest => .rest
  | .x c t => bif Nat.beq c 0 then drop0 t else .x c (drop0 t)
  | .X c t => .X c (drop0 t)
  | .D t => .D (drop0 t)
  | .P t => .P (drop0 t)
  | .C0 t => .C0 (drop0 t)
  | .C1 t => .C1 (drop0 t)
  | .C2 t => .C2 (drop0 t)
  | .C3 t => .C3 (drop0 t)
  | t => t

theorem den_drop0 (V : ℕ) (l : HT) (t : LT) : denL V l (drop0 t) = denL V l t := by
  induction t with
  | x c t ih =>
    unfold drop0
    cases hc : Nat.beq c 0
    · simp only [cond_false, denL, ih]
    · obtain rfl := beq_iff.mp hc
      simp only [cond_true, denL, ih, xs_zero]
  | _ => first | rfl | (rename_i ih; simp only [drop0, denL, ih])

theorem den_JZ (V : ℕ) (l : HT) : denL V (app C1 l) (tL ω (JZ .rest)) = denL 0 l J := by
  have h : unpre (drop0 (tL ω (JZ .rest))) J = some (.C1 .rest) := rfl
  rw [← den_drop0, den_J 0 V, unpre_ok h]
  rfl

theorem dL_JZ (r : ℕ) (t : LZ) : dL e ω (JZ (.C1 r t)) = denL 0 (xs r (dL e ω t)) J := by
  have h : unpZ (JZ .rest) (JZ (.C1 r t)) = some (.C1 r t) := rfl
  have h1 := unpZ_ok (ω := ω) (V := e.V) (l := e.l) h
  unfold dL
  rw [h1, ← den_JZ e.V]
  rfl

theorem dL_pFZ (k r : ℕ) (t : LZ) : dL e ω (pFZ k r t) = Fl^[k] (xs r (dL e ω t)) := by
  have std : dL e ω (.Q (.F k) r t) = Fl^[k] (xs r (dL e ω t)) := by simp only [dL, tL, denL]
  unfold pFZ
  cases hr : Nat.beq r 0
  · exact std
  · rw [cond_true]
    split
    · rename_i c r' t'
      obtain rfl := beq_iff.mp hr
      rw [xs_zero]
      simp only [dL, tL, denL, Nat.add_eq]
      rw [Nat.add_comm, Function.iterate_add_apply]
    · exact std

theorem pGZ_ok {k r : ℕ} {t : RZ} (hw : wf tb e (bR ω t)) :
    wf tb e (bR ω (pGZ k r t)) ∧ dR e ω (pGZ k r t) = Gr^[k] (xs r (dR e ω t)) := by
  have std : wf tb e (bR ω (.G k r t)) ∧ dR e ω (.G k r t) = Gr^[k] (xs r (dR e ω t)) := ⟨hw, dR_G _ _ _⟩
  unfold pGZ
  cases hr : Nat.beq r 0
  · exact std
  · rw [cond_true]
    split
    · rename_i c r' t'
      obtain rfl := beq_iff.mp hr
      refine ⟨hw, ?_⟩
      rw [xs_zero, dR_G, dR_G, Nat.add_eq, Nat.add_comm, Function.iterate_add_apply]
    · exact std

theorem gU_good (hT : Code tb T1) (hU : Uni tb) {ih : Kn} (H : HK tb e ω ih) {a : ℕ} {L : LZ} {m : ℕ} {R : RZ}
    (hw : wf tb e (bR ω R)) : GZ tb e ω (cf false (xs a (dL e ω L)) (xs m (dR e ω R))) (gU ih a L m R) := by
  have std : GZ tb e ω (cf false (xs a (dL e ω L)) (xs m (dR e ω R))) (ih .S a L m R) := H .S a L m R hw
  unfold gU
  split
  · rename_i s t
    cases hs : Nat.ble s UP
    · rw [cond_false]
      split
      · rename_i r t1 ht
        unfold uni1
        rw [frc_eq]
        generalize hk : mn (Nat.div (Nat.pred s) UP) (Nat.div (capZ R m false) UT) = k
        cases k with
        | zero => exact std
        | succ j =>
          refine strZ_good (a := 0) hw rfl trivial fun s' t' h1 h2 h3 => ?_
          have hsU : ¬ s ≤ UP := fun h' => by rw [Nat.ble_eq.mpr h'] at hs; cases hs
          have hk1 : j + 1 ≤ (s - 1) / UP := by rw [← hk]; exact (mn_le _ _).1
          have hk2 : (j + 1) * UP ≤ s - 1 := (Nat.le_div_iff_mul_le (by decide)).mp hk1
          obtain ⟨q, hq⟩ := Nat.exists_eq_add_of_le hk2
          have hsm : s = q + (j + 1) * UP + 1 := by omega
          have hG := pGZ_ok (k := j + 1) (r := s') h1
          have key := hU.many hT (j + 1) q (xs r (dL e ω t1)) (fun i => den e (bR ω R) m i) (chainZ hT h2)
          have hj : dL e ω t = denL 0 (xs r (dL e ω t1)) J := (unpZ_ok ht).trans (den_JZ e.V (xs r (dL e ω t1)))
          have hq1 : Nat.sub s (Nat.mul (j + 1) UP) = q + 1 := by
            change s - (j + 1) * UP = q + 1
            omega
          have e1 : dL e ω (.D 0 (.C1 s t)) = uL (q + (j + 1) * UP + 1) (xs r (dL e ω t1)) := by
            rw [dL_D, dL_C1, xs_zero, ← hsm, uL, hj]
          have e2 : dL e ω (.D 0 (.C1 (Nat.sub s (Nat.mul (j + 1) UP)) (JZ (.C1 0 (pFZ (j + 1) r t1))))) =
              uL (q + 1) (Fl^[j + 1] (xs r (dL e ω t1))) := by
            rw [dL_D, dL_C1, dL_JZ, dL_pFZ, hq1, xs_zero, xs_zero, uL]
          have hz := H .S 0 (.D 0 (.C1 (Nat.sub s (Nat.mul (j + 1) UP)) (JZ (.C1 0 (pFZ (j + 1) r t1))))) 0 (pGZ (j + 1) s' t') hG.1
          refine GZ.trans ?_ hz
          change Rc tb (cf false (xs 0 (dL e ω (.D 0 (.C1 s t)))) _) (cf false (xs 0 (dL e ω _)) (xs 0 (dR e ω _)))
          rw [e1, e2, hG.2, h3, xs_zero, xs_zero, xs_zero, xs_zero, ← dR_run]
          exact key
      · exact std
    · exact std
  · exact std

theorem zrun_good (hT : Code tb T1) (hU : Uni tb) : ∀ n, HK tb e ω (zrun n) := by
  intro n
  induction n with
  | zero => intro o a L m R hw; exact ⟨hw, Rc.refl _⟩
  | succ n ih =>
    intro o a L m R hw
    cases o with
    | L => exact gL_good hT ih (a := a) hw
    | S => exact gS_good hT ih hw
    | R => exact gR_good hT ih hw
    | P => exact gP_good hT ih (m := m) hw
    | U => exact gU_good hT hU ih hw

theorem eqZ_ok : ∀ (n : ℕ) {R S : RZ}, wf tb e (bR ω R) → eqZ n R S = true → wf tb e (bR ω S) ∧ dR e ω R = dR e ω S := by
  have key : ∀ {r r' : ℕ} {b : Bool}, (bif Nat.beq r r' then b else false) = true → r = r' ∧ b = true := by
    intro r r' b h
    cases hc : Nat.beq r r'
    · rw [hc] at h; cases h
    · rw [hc] at h; exact ⟨beq_iff.mp hc, h⟩
  intro n
  induction n with
  | zero => intro R S _ h; cases h
  | succ n ih =>
    intro R S hw h
    cases R with
    | nil => cases S <;> first | exact ⟨trivial, rfl⟩ | cases h
    | D r t =>
      cases S with
      | D r' t' =>
        obtain ⟨h1, h2⟩ := key (b := eqZ n t t') h
        have := ih (R := t) hw h2
        exact ⟨this.1, by rw [dR_D, dR_D, h1, this.2]⟩
      | _ => cases h
    | C r t =>
      cases S with
      | C r' t' =>
        obtain ⟨h1, h2⟩ := key (b := eqZ n t t') h
        have := ih (R := t) hw h2
        exact ⟨this.1, by rw [dR_C, dR_C, h1, this.2]⟩
      | _ => cases h
    | P r t =>
      cases S with
      | P r' t' =>
        obtain ⟨h1, h2⟩ := key (b := eqZ n t t') h
        have := ih (R := t) (wf_mkx.mp hw) h2
        exact ⟨wf_mkx.mpr this.1, by rw [dR_P, dR_P, h1, this.2]⟩
      | _ => cases h
    | G c r t =>
      cases S with
      | G c' r' t' =>
        have h : (bif Nat.beq c c' && Nat.beq r r' then eqZ n t t' else false) = true := h
        cases hc : (Nat.beq c c' && Nat.beq r r')
        · rw [hc] at h; cases h
        · rw [hc] at h
          rw [Bool.and_eq_true, beq_iff, beq_iff] at hc
          have := ih (R := t) hw h
          exact ⟨this.1, by rw [dR_G, dR_G, hc.1, hc.2, this.2]⟩
      | _ => cases h
    | W r t =>
      cases S with
      | W r' t' =>
        obtain ⟨h1, h2⟩ := key (b := eqZ n t t') h
        have := ih (R := t) ((wf_ch (t := .D (.x r (bR ω t)))).mp hw) h2
        exact ⟨wf_ch.mpr this.1, by rw [dR_W, dR_W, h1, this.2]⟩
      | _ => cases h
    | E m k r t =>
      have h : (match strZ t BZ r m r (fun r t => Fi.at .L 0 .nil r t) .fail with
        | .at _ _ _ r t => (match S with | .D r' t' => bif Nat.beq r r' then eqZ n t t' else false | _ => false)
        | .fail => false) = true := by cases S <;> exact h
      have hs := strZ_gen (tb := tb) (e := e) (t := t) (b := BZ) (s := r) (n := m) (o := r) (a := 0)
        (k := fun r t => Fi.at .L 0 .nil r t) (z := .fail)
        (Q := fun f => ∀ o a L s' t', f = Fi.at o a L s' t' → wf tb e (bR ω t') ∧ xs s' (dR e ω t') = den e (bR ω t) r m) hw.2.2 rfl
        (fun _ _ _ _ _ h => by cases h)
        (fun s' t' h1 _ h3 => by
          intro o a L s'' t'' h
          injection h with _ _ _ h4 h5
          subst h4 h5
          exact ⟨h1, h3⟩)
      split at h
      · rename_i o a L r1 t1 hr
        obtain ⟨h1, h2⟩ := hs _ _ _ _ _ hr
        cases S with
        | D r' t' =>
          obtain ⟨h3, h4⟩ := key (b := eqZ n t1 t') h
          have := ih h1 h4
          exact ⟨this.1, by rw [dR_E, ← h2, dR_D, h3, this.2]⟩
        | _ => cases h
      · cases h

end Uni

/- ### Stretches of the run -/

/-- the environment with unknown left half tape `l` -/
def ev (l : HT) : Env := ⟨0, l, fun _ => bl⟩

theorem den_ev (l l' : HT) (t : RT) : ∀ s i, den (ev l) t s i = den (ev l') t s i := by
  induction t with
  | nil => intro s i; rfl
  | x c t ih => intro s i; exact ih _ _
  | X c t ih => intro s i; exact ih _ _
  | D t ih => intro s i; simp only [den, ih]
  | C t ih => intro s i; simp only [den, ih]
  | P t ih => intro s i; simp only [den, ih]
  | G c t ih => intro s i; simp only [den, ih]
  | pend m k t ih => intro s i; simp only [den, ih]
  | hole m k => intro s i; rfl

theorem dR_ev (l l' : HT) (R : RZ) : dR (ev l) ω R = dR (ev l') ω R := den_ev l l' _ 0 0

theorem ok_ev (l l' : HT) (t : RT) : ∀ {s i}, ok tb (ev l) t s i → ok tb (ev l') t s i := by
  induction t with
  | nil => intro s i h; exact h
  | x c t ih => intro s i h; exact ih h
  | X c t ih => intro s i h; exact ih h
  | D t ih => intro s i h; exact ih h
  | C t ih => intro s i h; exact ⟨h.1, h.2.imp id ih⟩
  | P t ih => intro s i h; exact h
  | G c t ih => intro s i h; exact ih h
  | pend m k t ih => intro s i h; exact ⟨ih h.1, h.2.imp id ih⟩
  | hole m k => intro s i h; exact h

theorem wf_ev (l l' : HT) (t : RT) : wf tb (ev l) t → wf tb (ev l') t := by
  induction t with
  | pend m k t ih => intro h; exact ⟨h.1, ok_ev l l' _ h.2.1, ih h.2.2⟩
  | hole m k => intro h; exact h
  | nil => intro h; exact h
  | x c t ih => exact ih
  | X c t ih => exact ih
  | D t ih => exact ih
  | C t ih => exact ih
  | P t ih => exact ih
  | G c t ih => exact ih

def start0 : Late.HT → DC := fun _ => ⟨false, 0, ListBlank.mk [], ListBlank.mk []⟩

/-- The run from `c` reaches this state of the engine, for some rest of the left half tape. -/
def At0 (tb : Program 5) (ω : List ℕ) (c : Late.HT → DC) (o : Mo) (a : ℕ) (L : LZ) (m : ℕ) (R : RZ) : Prop :=
  ∃ l, wf tb (ev l) (bR ω R) ∧ Rc tb c (cz (ev l) ω o a L m R)

theorem chunk (hT : Code tb T1) {c : Late.HT → DC} {n : ℕ} {o o' : Mo} {a a' m m' : ℕ} {L L' : LZ} {R R' : RZ}
    (h : zchk n o a L m R o' a' L' m' R' = true) (hs : At0 tb ω c o a L m R) : At0 tb ω c o' a' L' m' R' := by
  obtain ⟨l, hw, hr⟩ := hs
  have hz := zrun_good hT (uni hT) n o a L m R hw
  unfold zchk at h
  split at h
  · cases h
  · rename_i o1 a1 L1 m1 R1 h1
    rw [h1] at hz
    simp only [Bool.and_eq_true, beq_iff] at h
    obtain ⟨⟨⟨⟨ho, ha⟩, hm⟩, hL⟩, hR⟩ := h
    have ho : o1 = o' := by cases o1 <;> cases o' <;> first | rfl | cases ho
    subst ho ha hm
    split at hL
    · cases hL
    · rename_i t ht
      have h2 := eqZ_ok 5000 hz.1 hR
      refine ⟨dL (ev l) ω t, wf_ev _ _ _ h2.1, hr.trans (hz.2.trans ?_)⟩
      have e1 : dL (ev l) ω L1 = dL (ev (dL (ev l) ω t)) ω L' := unpZ_ok ht
      have e2 : dR (ev l) ω R1 = dR (ev (dL (ev l) ω t)) ω R' := by rw [h2.2]; exact dR_ev _ _ _
      cases o1 <;> simp only [cz, e1, e2] <;> exact Rc.refl _

/- ### The end of the start-up phase -/

def KZ : RZ := .D 10347 <| .C 7635 <| .D 10355 <| .C 7619 <| .D 10387 <| .C 7555 <| .D 10515 <| .C 7299 <| .D 11027 <|
  .C 6275 <| .D 13075 <| .C 2179 <| .D 0 <| .D 7088 <| .C 1 <| .C 3849 <| .P 0 .nil

def drop0R : RT → RT
  | .x c t => bif Nat.beq c 0 then drop0R t else .x c (drop0R t)
  | .D t => .D (drop0R t)
  | .C t => .C (drop0R t)
  | .P t => .P (drop0R t)
  | t => t

theorem den_drop0R (e : Env) (t : RT) : ∀ s i, den e (drop0R t) s i = den e t s i := by
  induction t with
  | x c t ih =>
    intro s i
    unfold drop0R
    cases hc : Nat.beq c 0
    · simp only [cond_false, den, ih]
    · obtain rfl := beq_iff.mp hc
      simp only [cond_true, den, ih, Nat.add_zero]
  | D t ih => intro s i; simp only [drop0R, den, ih]
  | C t ih => intro s i; simp only [drop0R, den, ih]
  | P t ih => intro s i; simp only [drop0R, den, ih]
  | _ => intro s i; rfl

theorem den_KZ (l : HT) : xs 7639 (dR (ev l) ω KZ) = KH := by
  have h : drop0R (.x 7639 (bR ω KZ)) = K := rfl
  have h1 : KH = den (ev l) K 0 0 := den_ev id l K 0 0
  rw [h1, ← h, den_drop0R, den_x]
  rfl

/-- Skelet 1 has a finite certificate once a chain of checked stretches has led to the loop. -/
theorem skelet1_cert (hT : Code tb T1) {r : ℕ} (h : At0 tb ω start0 .S 0 (.C0 r .rest) 7639 KZ) : TabReg tb := by
  obtain ⟨l, _, n, hn⟩ := h
  refine skelet1 hT ⟨n, xs r l (ListBlank.mk []), ?_⟩
  have g := hn (ListBlank.mk [])
  have e1 : cz (ev l) ω .S 0 (.C0 r .rest) 7639 KZ = cf false (app C0 (xs r l)) KH := by
    simp only [cz, xs_zero, den_KZ]
    rfl
  rw [e1] at g
  rw [KH_const _ (ListBlank.mk [])]
  exact g

end BB5.Sk1

/- Skelet 1: states as lists of numbers. `nxt` computes the next state while the file is read; nothing is claimed about it.
The kernel decodes both states and runs the engine `zrun` between them. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

/- ### Computing states -/

structure ZS where
  o : Mo
  a : ℕ
  L : LZ
  m : ℕ
  R : RZ

def capT : RZ → ℕ → Bool → ℕ
  | .nil, _, _ => 0
  | .D r t, _, _ => capT t r false
  | .C r t, s, g => min (if g then 2 * s - 4 else s) (capT t r true / 4)
  | .P 0 .nil, _, _ => huge
  | .P _ _, _, _ => 0
  | .G _ r t, _, _ => capT t r false
  | .E m k _ _, _, _ => k - m
  | .W r t, _, _ => capT t r false

def strT : RZ → ℕ → ℕ → ℕ → ℕ → Option (ℕ × RZ)
  | .nil, _, _, _, _ => none
  | .D r t, 0, _, n, o => let c := capT t r false; if n ≤ c then some (o, .E n c r t) else none
  | .D r t, b + 1, _, n, o => match strT t b r n r with | some (r, t) => some (o, .D r t) | none => none
  | .C r t, b, s, n, o => if n ≤ s then (let s := r + 2 * (n - 1)
      match strT t b s (4 * n) (s + 2) with | some (r, t) => some (o - n, .C r t) | none => none) else none
  | .P 0 .nil, _, _, _, o => some (o, .P 0 .nil)
  | .P _ _, _, _, _, _ => none
  | .G c r t, b, _, n, o => match strT t b r n r with | some (r, t) => some (o, .G c r t) | none => none
  | .E m c r t, _, _, n, o => if m + n ≤ c then some (o, .E (m + n) c r t) else none
  | .W r t, b, _, n, o => match strT t b r n r with | some (r, t) => some (o, .W r t) | none => none

def opT (r : ℕ) (t : RZ) (m : ℕ) : ℕ × RZ := match strT t 2 r m r with | some x => x | none => (r, t)

def unxT : ℕ → RZ → ℕ × RZ
  | r + 1, t => (r, t)
  | 0, .G c r t => (299, .D 30826 (.D 72142 (.D 3076 (.D 1538 (if c ≤ 1 then .D r t else .D 0 (.G (c - 1) r t))))))
  | 0, t => (0, t)

def lT : LZ → ℕ → RZ → ZS
  | .nil, m, .C r t => let (q, t) := unxT r t; ⟨.P, q, .D 0 (.C1 0 .nil), m, t⟩
  | .D r t, m, R => lT t r (.D m R)
  | .C3 r t, m, R => lT t r (.C m R)
  | .P r t, m, R => lT t r (.P m R)
  | .Q (.G c) r t, m, R => lT t r (.G c m R)
  | .Q .W r t, m, R => lT t r (.W m R)
  | .C0 r t, m, R => match strT R 2 m 3 m with | some (r', R) => lT t r (.C (r' + 2) R) | none => ⟨.S, 1, .C1 r t, m, R⟩
  | .C1 r t, m, R => match strT R 2 m 2 m with | some (r', R) => lT t r (.C (r' + 1) R) | none => ⟨.S, 0, .C2 r t, m, R⟩
  | .C2 r t, m, R => match strT R 2 m 1 m with | some (r', R) => lT t r (.C (r' + 1) R) | none => ⟨.R, 1, .C3 r t, m, R⟩
  | .Q .F0 r t, m, R => ⟨.S, 1, .Q .F1 r t, m, R⟩
  | .Q .F1 r t, m, R => ⟨.S, 0, .Q .F2 r t, m, R⟩
  | .Q .F2 r t, m, R => ⟨.S, 1, .Q .F3 r t, m, R⟩
  | .Q .F3 r t, m, R => ⟨.S, 0, .D 0 (.C1 0 (.P (r - 1) t)), m, R⟩
  | .Q .G0 r t, m, R => ⟨.S, 1, .Q .G1 r t, m, R⟩
  | .Q .G1 r t, m, R => ⟨.S, 0, .Q .G2 r t, m, R⟩
  | .Q .G2 r t, m, R => ⟨.S, 1, .D 0 (.P r t), m, R⟩
  | L, m, R => ⟨.L, 0, L, m, R⟩

def cT : LZ → ℕ → RZ → ZS
  | .D l t, r, R => ⟨.S, 1, .P l t, r, R⟩
  | .C0 l t, r, R => ⟨.S, 0, .Q .G0 l t, r, R⟩
  | .C2 l t, r, R => ⟨.S, 0, .Q .F0 l t, r, R⟩
  | L, r, R => ⟨.R, 0, L, r, R⟩

def rT : RZ → ℕ → LZ → ZS
  | .nil, 0, .D r t => ⟨.L, 0, t, r + 1, .nil⟩
  | .nil, v, L => ⟨.L, 0, L, v - 1, .C 1 (.P 0 .nil)⟩
  | .D r t, v, L => rT t r (.D v L)
  | .C r t, 0, L => cT L r t
  | .C r t, v + 1, L => ⟨.S, 0, .C0 v L, r, t⟩
  | .P r t, v, L => ⟨.P, v + r, L, 0, t⟩
  | .G c r t, v, L => rT t r (.Q (.G c) v L)
  | .W r t, v, L => rT t r (.Q .W v L)
  | .E m _ r t, v, L => let (r, t) := opT r t m; ⟨.R, r, .D v L, 0, t⟩

def pD0T (a : ℕ) (L : LZ) : RZ → ZS
  | .D r t => let (q, t) := unxT r t; ⟨.S, 0, .D 0 (.C1 0 (.C2 a L)), q, t⟩
  | .C r t => let (q, t) := unxT r t; ⟨.P, q, .D 0 (.Q .G1 a L), 0, t⟩
  | .P r t => ⟨.U, 0, .D 0 (.C1 a L), r, t⟩
  | .G c r t => ⟨.P, 0, .Q (.H c) a L, 0, .D r t⟩
  | .E m _ r t => let (r, t) := opT r t m; let (q, t) := unxT r t; ⟨.S, 0, .D 0 (.C1 0 (.C2 a L)), q, t⟩
  | R => ⟨.P, a, L, 0, .D 0 R⟩

def pT (a : ℕ) (L : LZ) : RZ → ZS
  | .nil => ⟨.L, 0, L, a, .P 0 .nil⟩
  | .D r t => if r = 0 then pD0T a L t else ⟨.P, r - 1, .D 0 (.C1 a L), 0, t⟩
  | .E m _ r t => let (r, t) := opT r t m; if r = 0 then pD0T a L t else ⟨.P, r - 1, .D 0 (.C1 a L), 0, t⟩
  | .C r t => let (q, t) := unxT r t; ⟨.L, 0, L, a, .P 0 (.D 0 (.P q t))⟩
  | .P r t => ⟨.S, a + 1, L, r, t⟩
  | R => ⟨.P, a, L, 0, R⟩

def uT (a : ℕ) (L : LZ) (m : ℕ) (R : RZ) : ZS :=
  match a, L with
  | 0, .D 0 (.C1 s t) => if s ≤ UP then ⟨.S, a, L, m, R⟩ else
    (match unpZ (JZ .rest) t with
      | some (.C1 r t) =>
        let k := min ((s - 1) / UP) (capT R m false / UT)
        if k = 0 then ⟨.S, a, L, m, R⟩ else
          (match strT R 2 m (k * UT) m with
          | some (m', R) => ⟨.S, 0, .D 0 (.C1 (s - k * UP) (JZ (.C1 0 (pFZ k r t)))), 0, pGZ k m' R⟩
          | none => ⟨.S, a, L, m, R⟩)
      | _ => ⟨.S, a, L, m, R⟩)
  | _, _ => ⟨.S, a, L, m, R⟩

def stT (s : ZS) : ZS := match s.o with
  | .L => lT s.L s.m s.R
  | .S => (match strT s.R 2 s.m 1 s.m with | some (r, R) => ⟨.L, 0, s.L, s.a + r, R⟩ | none => ⟨.R, s.a, s.L, s.m, s.R⟩)
  | .R => rT s.R (s.a + s.m) s.L
  | .P => pT s.a s.L s.R
  | .U => uT s.a s.L s.m s.R

def runT : ℕ → ZS → ZS
  | 0, s => s
  | n + 1, s => runT n (stT s)

/-- carry out all pending strides -/
def flT : ℕ → RZ → RZ
  | 0, R => R
  | _ + 1, .nil => .nil
  | n + 1, .D r t => .D r (flT n t)
  | n + 1, .C r t => .C r (flT n t)
  | n + 1, .P r t => .P r (flT n t)
  | n + 1, .G c r t => .G c r (flT n t)
  | n + 1, .W r t => .W r (flT n t)
  | n + 1, .E m _ r t => let (r, t) := opT r t m; .D r (flT n t)

/- ### Encoding: word + 16 (run + 2^128 count) -/

def BG : ℕ := 0x100000000000000000000000000000000

def enL : ℕ → LZ → List ℕ → List ℕ
  | _, .nil, l => 14 :: l
  | 0, _, l => 15 :: l
  | _, .rest, l => 15 :: l
  | k + 1, .D r t, l => enL k t ((16 * r) :: l)
  | k + 1, .C0 r t, l => enL k t ((16 * r + 1) :: l)
  | k + 1, .C1 r t, l => enL k t ((16 * r + 2) :: l)
  | k + 1, .C2 r t, l => enL k t ((16 * r + 3) :: l)
  | k + 1, .C3 r t, l => enL k t ((16 * r + 4) :: l)
  | k + 1, .P r t, l => enL k t ((16 * r + 5) :: l)
  | k + 1, .Q w r t, l =>
    let (i, c) : ℕ × ℕ := match w with
      | .F0 => (0, 0) | .F1 => (1, 0) | .F2 => (2, 0) | .F3 => (3, 0) | .G0 => (4, 0) | .G1 => (5, 0) | .G2 => (6, 0) | .W => (7, 0)
      | .F c => (8, c) | .G c => (9, c) | .H c => (10, c)
    enL k t ((16 * (r + BG * (i + 16 * c)) + 6) :: l)

def enR : RZ → List ℕ → List ℕ
  | .nil, l => l
  | .D r t, l => enR t ((16 * r) :: l)
  | .C r t, l => enR t ((16 * r + 1) :: l)
  | .P r t, l => enR t ((16 * r + 2) :: l)
  | .W r t, l => enR t ((16 * r + 3) :: l)
  | .G c r t, l => enR t ((16 * (r + BG * c) + 4) :: l)
  | .E _ _ _ _, l => l

abbrev ES := (ℕ × ℕ × ℕ) × List ℕ × List ℕ

/- ### Decoding, for the kernel: the list starts with the word farthest from the head -/

section Dec

variable {β : Type}

noncomputable def nr (z : β) (s : ℕ → β) (n : ℕ) : β := Nat.rec (motive := fun _ => β) z (fun n _ => s n) n

noncomputable def cas (x : ℕ) (a b c d e f g : ℕ → β) : β :=
  frc (Nat.div x 16) fun r => nr (a r) (nr (b r) (nr (c r) (nr (d r) (nr (e r) (nr (f r) fun _ => g r))))) (Nat.mod x 16)

def rare (i c : ℕ) : Rr := match i with
  | 0 => .F0 | 1 => .F1 | 2 => .F2 | 3 => .F3 | 4 => .G0 | 5 => .G1 | 6 => .G2 | 7 => .W | 8 => .F c | 9 => .G c | _ => .H c

noncomputable def tkL (x : ℕ) (acc : LZ) (k : LZ → β) : β :=
  cas x (fun r => k (.D r acc)) (fun r => k (.C0 r acc)) (fun r => k (.C1 r acc)) (fun r => k (.C2 r acc)) (fun r => k (.C3 r acc))
    (fun r => k (.P r acc)) (fun r => bif Nat.beq x 14 then k .nil else bif Nat.beq x 15 then k .rest else
      frc (Nat.mod r BG) fun q => frc (Nat.div r BG) fun y => frc (Nat.mod y 16) fun i => frc (Nat.div y 16) fun c =>
        k (.Q (rare i c) q acc))

noncomputable def tkR (x : ℕ) (acc : RZ) (k : RZ → β) : β :=
  cas x (fun r => k (.D r acc)) (fun r => k (.C r acc)) (fun r => k (.P r acc)) (fun r => k (.W r acc))
    (fun r => frc (Nat.mod r BG) fun q => frc (Nat.div r BG) fun c => k (.G c q acc)) (fun _ => k acc) (fun _ => k acc)

noncomputable def deL (l : List ℕ) : LZ → (LZ → β) → β :=
  List.rec (motive := fun _ => LZ → (LZ → β) → β) (fun acc k => k acc) (fun x _ ih acc k => tkL x acc fun acc => ih acc k) l

noncomputable def deR (l : List ℕ) : RZ → (RZ → β) → β :=
  List.rec (motive := fun _ => RZ → (RZ → β) → β) (fun acc k => k acc) (fun x _ ih acc k => tkR x acc fun acc => ih acc k) l

theorem cas_map {γ : Type} (h : β → γ) (x : ℕ) (a b c d e f g : ℕ → β) : h (cas x a b c d e f g) =
    cas x (fun r => h (a r)) (fun r => h (b r)) (fun r => h (c r)) (fun r => h (d r)) (fun r => h (e r)) (fun r => h (f r))
      (fun r => h (g r)) := by
  unfold cas
  rw [frc_eq, frc_eq]
  rcases Nat.mod x 16 with _ | _ | _ | _ | _ | _ | n <;> rfl

theorem tkL_k (x : ℕ) (acc : LZ) (k : LZ → β) : tkL x acc k = k (tkL x acc id) := by
  unfold tkL
  rw [cas_map k]
  congr 1
  funext r
  simp only [frc_eq, id]
  cases Nat.beq x 14 <;> cases Nat.beq x 15 <;> rfl

theorem tkR_k (x : ℕ) (acc : RZ) (k : RZ → β) : tkR x acc k = k (tkR x acc id) := by
  unfold tkR
  rw [cas_map k]
  simp only [frc_eq, id]

theorem deL_k (l : List ℕ) : ∀ (acc : LZ) (k : LZ → β), deL l acc k = k (deL l acc id) := by
  induction l with
  | nil => intro acc k; rfl
  | cons x l ih =>
    intro acc k
    change tkL x acc (fun acc => deL l acc k) = k (tkL x acc fun acc => deL l acc id)
    rw [tkL_k x acc fun acc => deL l acc k, tkL_k x acc fun acc => deL l acc id]
    exact ih _ k

theorem deR_k (l : List ℕ) : ∀ (acc : RZ) (k : RZ → β), deR l acc k = k (deR l acc id) := by
  induction l with
  | nil => intro acc k; rfl
  | cons x l ih =>
    intro acc k
    change tkR x acc (fun acc => deR l acc k) = k (tkR x acc fun acc => deR l acc id)
    rw [tkR_k x acc fun acc => deR l acc k, tkR_k x acc fun acc => deR l acc id]
    exact ih _ k

end Dec

def moN : ℕ → Mo
  | 0 => .L | 1 => .S | 2 => .R | 3 => .P | _ => .U

def nMo : Mo → ℕ
  | .L => 0 | .S => 1 | .R => 2 | .P => 3 | .U => 4

noncomputable def dL0 (l : List ℕ) : LZ := deL l .nil id
noncomputable def dR0 (l : List ℕ) : RZ := deR l .nil id

noncomputable def ck (n : ℕ) (e e' : ES) : Bool :=
  frc e.1.2.1 fun a => frc e.1.2.2 fun m => frc e'.1.2.1 fun a' => frc e'.1.2.2 fun m' =>
  deL e.2.1 .nil fun L => deR e.2.2 .nil fun R => deL e'.2.1 .nil fun L' => deR e'.2.2 .nil fun R' =>
    zchk n (moN e.1.1) a L m R (moN e'.1.1) a' L' m' R'

/-- the machine gets from `c` to the state `e`, for some rest of the left half tape -/
def AtE (tb : Program 5) (ω : List ℕ) (c : Late.HT → DC) (e : ES) : Prop :=
  At0 tb ω c (moN e.1.1) e.1.2.1 (dL0 e.2.1) e.1.2.2 (dR0 e.2.2)

theorem ck_ok {tb : Program 5} {ω : List ℕ} {c : Late.HT → DC} (hT : Code tb T1) {n : ℕ} {e e' : ES} (h : ck n e e' = true)
    (hs : AtE tb ω c e) : AtE tb ω c e' := by
  unfold ck at h
  rw [frc_eq, frc_eq, frc_eq, frc_eq, deL_k, deR_k, deL_k, deR_k] at h
  exact chunk hT h hs

/- ### Steps of the chain -/

def deE (e : ES) : ZS := ⟨moN e.1.1, e.1.2.1, go (e.2.1) .nil, e.1.2.2, goR e.2.2 .nil⟩
where
  go : List ℕ → LZ → LZ
    | [], t => t
    | x :: l, t => go l (let r := x / 16; match x % 16 with
      | 0 => .D r t | 1 => .C0 r t | 2 => .C1 r t | 3 => .C2 r t | 4 => .C3 r t | 5 => .P r t
      | 14 => .nil | 15 => .rest | _ => .Q (rare (r / BG % 16) (r / BG / 16)) (r % BG) t)
  goR : List ℕ → RZ → RZ
    | [], t => t
    | x :: l, t => goR l (let r := x / 16; match x % 16 with
      | 0 => .D r t | 1 => .C r t | 2 => .P r t | 3 => .W r t | _ => .G (r / BG) (r % BG) t)

/-- the state `n` steps later, with `k` words on the left -/
def nxt (n k : ℕ) (e : ES) : ES := let s := runT n (deE e); ((nMo s.o, s.a, s.m), enL k s.L [], enR (flT 100000 s.R) [])

end BB5.Sk1

/- Skelet 1: from states of the engine to configurations of a machine `P` that contains the table, and back. -/

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

/- ### Tape words -/

/-- The word of a list of pairs `(i, r)`: word number `i`, then `r` words `x`. -/
def TT (z : List (ℕ × ℕ)) : List (Fin 2) := z.flatMap fun p =>
  (([[2], [1, 2], [2, 1], [1, 1], [1, 0, 2], [2, 3, 2], [2, 4]] : List (List ℕ)).getD p.1 [] ++ List.replicate (2 * p.2) 2).flatMap
    fun k => List.replicate k 1 ++ [0]

def wd (i : ℕ) : List Symbol :=
  (([[2], [1, 2], [2, 1], [1, 1], [1, 0, 2], [2, 3, 2], [2, 4]] : List (List ℕ)).getD i []).flatMap fun k => List.replicate k 1 ++ [0]

def rx (r : ℕ) : List Symbol := (List.replicate (2 * r) 2).flatMap fun k => List.replicate k 1 ++ [0]

theorem TT_cons (i r : ℕ) (z : List (ℕ × ℕ)) : TT ((i, r) :: z) = wd i ++ (rx r ++ TT z) := by
  simp only [TT, wd, rx, List.flatMap_cons, List.flatMap_append, List.append_assoc]

theorem TT_append (y z : List (ℕ × ℕ)) : TT (y ++ z) = TT y ++ TT z := by simp only [TT, List.flatMap_append]

theorem rx_succ (r : ℕ) : rx (r + 1) = xw ++ rx r := by
  unfold rx
  rw [show 2 * (r + 1) = 2 * r + 1 + 1 by ring, List.replicate_succ, List.replicate_succ, List.flatMap_cons, List.flatMap_cons,
    ← List.append_assoc]
  rfl

theorem app2 (u v : List Symbol) (X : Late.HT) : Late.app u (Late.app v X) = Late.app (u ++ v) X := (ListBlank.append_assoc _ _ _).symm

theorem xs_rx (r : ℕ) (Y : HT) (i : Late.HT) : xs r Y i = Late.app (rx r) (Y i) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change Late.app xw (xs r Y i) = _
    rw [ih, app2, rx_succ]

theorem tok (j r : ℕ) (z : List (ℕ × ℕ)) (u : List Symbol) (hu : u = wd j) (Y : HT) (i X : Late.HT) (h : Y i = Late.app (TT z) X) :
    app u (xs r Y) i = Late.app (TT ((j, r) :: z)) X := by
  change Late.app u (xs r Y i) = _
  rw [xs_rx, h, app2, app2, TT_cons, hu, List.append_assoc]

def lsL : LZ → List (ℕ × ℕ)
  | .D r t => (1, r) :: lsL t
  | .C0 r t => (5, r) :: lsL t
  | .C1 r t => (4, r) :: lsL t
  | .C2 r t => (6, r) :: lsL t
  | .C3 r t => (3, r) :: lsL t
  | .P r t => (0, r) :: lsL t
  | _ => []

/-- only common words, and an unknown rest -/
def plL : LZ → Bool
  | .rest => true
  | .D _ t => plL t
  | .C0 _ t => plL t
  | .C1 _ t => plL t
  | .C2 _ t => plL t
  | .C3 _ t => plL t
  | .P _ t => plL t
  | _ => false

def lsR (ω : List ℕ) : RZ → List (ℕ × ℕ)
  | .D r t => (2, r) :: lsR ω t
  | .C r t => (3, r) :: lsR ω t
  | .P r t => (0, r) :: lsR ω t
  | .W r t => ω.map (Prod.mk 2) ++ (2, r) :: lsR ω t
  | _ => []

def plR : RZ → Bool
  | .nil => true
  | .D _ t => plR t
  | .C _ t => plR t
  | .P _ t => plR t
  | .W _ t => plR t
  | _ => false

theorem dL_ls (l : HT) (ω : List ℕ) (i : Late.HT) : ∀ {L : LZ}, plL L = true → dL (ev l) ω L i = Late.app (TT (lsL L)) (l i) := by
  intro L
  induction L with
  | nil => intro h; cases h
  | rest => intro _; rfl
  | Q w r t _ => intro h; cases h
  | D r t ih => intro h; exact tok 1 r _ Dl rfl _ i _ (ih h)
  | C0 r t ih => intro h; exact tok 5 r _ C0 rfl _ i _ (ih h)
  | C1 r t ih => intro h; exact tok 4 r _ C1 rfl _ i _ (ih h)
  | C2 r t ih => intro h; exact tok 6 r _ C2 rfl _ i _ (ih h)
  | C3 r t ih => intro h; exact tok 3 r _ C3 rfl _ i _ (ih h)
  | P r t ih => intro h; exact tok 0 r _ Pw rfl _ i _ (ih h)

theorem WR_ls (ω : List ℕ) (X : HT) (i : Late.HT) : WR ω X i = Late.app (TT (ω.map (Prod.mk 2))) (X i) := by
  induction ω with
  | nil => rfl
  | cons a w ih => exact tok 2 a _ Dr rfl _ i _ ih

theorem dR_ls {e : Env} (ω : List ℕ) (i : Late.HT) : ∀ {R : RZ}, plR R = true →
    dR e ω R i = Late.app (TT (lsR ω R)) (ListBlank.mk []) := by
  intro R
  induction R with
  | nil => intro _; rfl
  | G c r t _ => intro h; cases h
  | E m k r t _ => intro h; cases h
  | D r t ih => intro h; rw [dR_D]; exact tok 2 r _ Dr rfl _ i _ (ih h)
  | C r t ih => intro h; rw [dR_C]; exact tok 3 r _ C3 rfl _ i _ (ih h)
  | P r t ih => intro h; rw [dR_P]; exact tok 0 r _ Pw rfl _ i _ (ih h)
  | W r t ih =>
    intro h
    rw [dR_W, WR_ls, tok 2 r _ Dr rfl _ i _ (ih h), app2]
    change _ = Late.app (TT (ω.map (Prod.mk 2) ++ (2, r) :: lsR ω t)) _
    rw [TT_append]

theorem wf_pl {tb : Program 5} {e : Env} (ω : List ℕ) : ∀ {R : RZ}, plR R = true → wf tb e (bR ω R) := by
  intro R
  induction R with
  | nil => intro _; trivial
  | G c r t _ => intro h; cases h
  | E m k r t _ => intro h; cases h
  | D r t ih => intro h; exact ih h
  | C r t ih => intro h; exact ih h
  | P r t ih => intro h; exact wf_mkx.mpr (ih h)
  | W r t ih => intro h; exact (wf_ch (t := .D (.x r (bR ω t)))).mpr (ih h)

/- ### Configurations -/

/-- state `A`, the head on the first cell of `r`, the cells to the left are `l`, nearest first -/
def cfg (l r : List (Fin 2)) : DC := ⟨false, 0, ListBlank.mk r, ListBlank.mk l⟩

/-- the two halves of the tape in the state `e`; the word `P` in front belongs to mode `P` -/
def txL (e : ES) (L : LZ) : List (ℕ × ℕ) := (7, e.1.2.1) :: lsL L
def txR (ω : List ℕ) (e : ES) (R : RZ) : List (ℕ × ℕ) := if e.1.1 = 3 then (0, 0) :: lsR ω R else lsR ω R

/-- a state that can be written down: mode `P`, or mode `R` without a run in front -/
def nice (e : ES) (L : LZ) (R : RZ) : Bool := plL L && plR R && (Nat.beq e.1.1 3 || (Nat.beq e.1.1 2 && Nat.beq e.1.2.2 0))

theorem cz_cfg {e : ES} {ω : List ℕ} {L : LZ} {R : RZ} (h : nice e L R = true) (l : HT) (u : List (Fin 2)) (i : Late.HT)
    (hu : l i = ListBlank.mk u) :
    cz (ev l) ω (moN e.1.1) e.1.2.1 L e.1.2.2 R i = cfg (TT (txL e L) ++ u) (TT (txR ω e R)) := by
  obtain ⟨⟨o, a, m⟩, e1, e2⟩ := e
  simp only [nice, Bool.and_eq_true, Bool.or_eq_true, beq_iff] at h
  obtain ⟨⟨hL, hR⟩, h⟩ := h
  have mk_app : ∀ v w : List Symbol, Late.app v (ListBlank.mk w) = ListBlank.mk (v ++ w) := fun v w => ListBlank.append_mk _ _
  have h1 : xs a (dL (ev l) ω L) i = ListBlank.mk (TT ((7, a) :: lsL L) ++ u) := by
    have := tok 7 a _ [] rfl (dL (ev l) ω L) i _ (dL_ls l ω i hL)
    rw [hu, mk_app] at this
    exact this
  have h2 : dR (ev l) ω R i = ListBlank.mk (TT (lsR ω R)) := by
    have := dR_ls (e := ev l) ω i hR
    rwa [mk_app, List.append_nil] at this
  rcases h with rfl | ⟨rfl, rfl⟩
  · have h3 : app Pw (dR (ev l) ω R) i = ListBlank.mk (TT ((0, 0) :: lsR ω R)) := by
      have := tok 0 0 _ Pw rfl (dR (ev l) ω R) i _ (dR_ls ω i hR)
      rwa [xs_zero, mk_app, List.append_nil] at this
    change (⟨false, 0, app Pw (dR (ev l) ω R) i, xs a (dL (ev l) ω L) i⟩ : DC) = ⟨false, 0, _, _⟩
    rw [h1, h3]; rfl
  · change (⟨false, 0, xs 0 (dR (ev l) ω R) i, xs a (dL (ev l) ω L) i⟩ : DC) = ⟨false, 0, _, _⟩
    rw [xs_zero, h1, h2]; rfl

/- ### The table of a machine -/

def tabOf (P : MachineOf 5) : List (Key 5) → Program 5
  | [] => []
  | k :: l => match ongoing P k with
    | some m => (k, m) :: tabOf P l
    | none => tabOf P l

theorem get_tabOf (P : MachineOf 5) (k : Key 5) : ∀ l : List (Key 5), (tabOf P l).get k = if k ∈ l then ongoing P k else none := by
  intro l
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold tabOf
    split
    · rename_i m hm
      unfold Program.get
      by_cases h : k = a
      · subst h; simp [hm]
      · simp [h, ih]
    · rename_i hm
      by_cases h : k = a
      · subst h; simp [hm, ih]
      · simp [h, ih]

def keys : List (Key 5) := [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 1), (3, 0), (3, 1), (4, 0), (4, 1)]

/-- all moves of `P` that do not halt -/
def tbl (P : MachineOf 5) : Program 5 := tabOf P keys

theorem get_tbl (P : MachineOf 5) (k : Key 5) : (tbl P).get k = ongoing P k := by
  unfold tbl
  rw [get_tabOf, if_pos]
  revert k; decide

theorem matches_tbl (P : MachineOf 5) : Matches P (tbl P) := fun k m h => by rwa [get_tbl] at h

/-- `P` contains the table with code `T1`. -/
def Ext (P : Machine (Fin 2) (Fin 5)) : Prop := ∀ (q : Fin 5) (a : Fin 2) (x : ℕ), 9541971929099 / 21 ^ (2 * q.val + a.val) % 21 = x + 1 →
  P q a = some (some (Fin.ofNat 5 (x / 4)), Stmt.write (Fin.ofNat 2 (x / 2)) (if x % 2 = 1 then Dir.right else Dir.left))

theorem code_tbl {P : Machine (Fin 2) (Fin 5)} (h : Ext P) : Code (tbl P) T1 := by
  intro q a m hm
  rw [get_tbl]
  have hm : mvOf (9541971929099 / 21 ^ (2 * q.val + a.val) % 21) = some m := hm
  cases hd : 9541971929099 / 21 ^ (2 * q.val + a.val) % 21 with
  | zero => rw [hd] at hm; cases hm
  | succ x =>
    rw [hd] at hm
    have hm : some (⟨Fin.ofNat 5 (x / 4), Fin.ofNat 2 (x / 2), Nat.beq (x % 2) 0⟩ : Move 5) = some m := hm
    have hP := h q a x hd
    rw [← hm]
    unfold ongoing
    rw [hP]
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h0 <;> rw [h0] <;> rfl

/-- A run of `P` that does not halt is a run of every machine with the same moves. -/
theorem same_run {P M : MachineOf 5} (hM : Matches M (tbl P)) {c : Cfg Symbol (Fin 5)} : ∀ (n : ℕ) {q : Fin 5} {T : Tape Symbol},
    P.multiStep c n = some ⟨some q, T⟩ → M.multiStep c n = some ⟨some q, T⟩ := by
  have succ : ∀ (M : MachineOf 5) (n : ℕ), M.multiStep c (n + 1) = (M.multiStep c n).bind M.step := fun M n =>
    Function.iterate_succ_apply' _ _ _
  intro n
  induction n with
  | zero => intro q T h; exact h
  | succ n ih =>
    intro q T h
    rw [succ] at h ⊢
    cases hc : P.multiStep c n with
    | none => rw [hc] at h; cases h
    | some c' =>
      rw [hc, Option.bind_some] at h
      obtain ⟨r, T'⟩ := c'
      cases r with
      | none => cases h
      | some r =>
        have st : ∀ M : MachineOf 5, M.step ⟨some r, T'⟩ =
            (M r T'.head).map fun x => ⟨x.1, (T'.write x.2.symbol).move x.2.dir⟩ := fun _ => rfl
        rw [ih hc, Option.bind_some]
        rw [st] at h
        have key : M r T'.head = P r T'.head := by
          cases hp : P r T'.head with
          | none => rw [hp] at h; cases h
          | some s =>
            obtain ⟨q', b, d⟩ := s
            rw [hp] at h
            have hq : q' = some q := by
              have := Option.some.inj h
              exact congrArg Cfg.q this
            subst hq
            have ho : ∃ m : Move 5, ongoing P (r, T'.head) = some m := by
              unfold ongoing
              rw [hp]
              cases d
              · exact ⟨_, rfl⟩
              · exact ⟨_, rfl⟩
            obtain ⟨m, hm⟩ := ho
            have h1 := ongoing_command P _ m hm
            have h2 := ongoing_command M _ m (hM _ _ (by rw [get_tbl]; exact hm))
            rw [← hp]; exact h2.trans h1.symm
        rw [st, key, h]

/- ### Start and end of a stretch -/

/-- start of a stretch -/
theorem at_cfg {tb : Program 5} {e : ES} {ω : List ℕ} {A B : List (ℕ × ℕ)} (u : List (Fin 2)) (h : nice e (dL0 e.2.1) (dR0 e.2.2) = true)
    (hA : txL e (dL0 e.2.1) = A) (hB : txR ω e (dR0 e.2.2) = B) {c : Late.HT → DC} (hc : Rc tb c fun _ => cfg (TT A ++ u) (TT B)) :
    AtE tb ω c e := by
  refine ⟨fun _ => ListBlank.mk u, wf_pl ω (by simp only [nice, Bool.and_eq_true] at h; exact h.1.2), ?_⟩
  obtain ⟨n, hn⟩ := hc
  refine ⟨n, fun i => ?_⟩
  rw [cz_cfg h _ u i rfl, hA, hB]
  exact hn i

/- ### The last sweep over the block -/

theorem p_W {tb : Program 5} (hT : Code tb T1) : ∀ (w : List ℕ), (∀ r ∈ w, 0 < r) → ∀ Y Z : HT, ∃ Y' : HT,
    Rc tb (cf false Y (app Pw (WR w Z))) (cf false Y' (app Pw Z)) := by
  intro w
  induction w with
  | nil => intro _ Y Z; exact ⟨Y, Rc.refl _⟩
  | cons a w ih =>
    intro h Y Z
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (h a (by simp)))
    obtain ⟨Y', hY⟩ := ih (fun r hr => h r (by simp [hr])) (xs j (app Dl (app C1 Y))) Z
    exact ⟨Y', ((r_PDx hT _ _).trans (r_Pxs hT _ _ _)).trans hY⟩

theorem sweepW {tb : Program 5} {ω : List ℕ} {c : Late.HT → DC} (hT : Code tb T1) (hω : ∀ r ∈ ω, 0 < r) {a m j : ℕ} {L : LZ} {R : RZ}
    (h : At0 tb ω c .P a L m (.W (j + 1) R)) : At0 tb ω c .P j (.D 0 .rest) 0 R := by
  obtain ⟨l, hw, hr⟩ := h
  obtain ⟨Y', hY⟩ := p_W hT ω hω (xs a (dL (ev l) ω L)) (app Dr (xs (j + 1) (dR (ev l) ω R)))
  refine ⟨app C1 Y', wf_ev _ _ _ ((wf_ch (t := .D (.x (j + 1) (bR ω R)))).mp hw), hr.trans ?_⟩
  change Rc tb (cf false _ (app Pw (dR (ev l) ω (.W (j + 1) R)))) (cf false (xs j (app Dl (xs 0 (app C1 Y')))) (app Pw (dR _ ω R)))
  rw [dR_W, dR_ev (app C1 Y') l R, xs_zero]
  exact hY.trans ((r_PDx hT _ _).trans (r_Pxs hT _ _ _))

end BB5.Sk1

namespace BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late

/-! ### The run -/

section Run

variable {tb : Program 5} {ω : List ℕ} {c : Late.HT → DC}

def s0 : ES := ((2, 1, 0), [15, 0, 448562, 0, 224274, 0, 44722, 0, 774738, 0, 679090, 0, 317362, 0, 190482, 0, 65714, 0, 49170, 0, 24594, 0, 4788], [2, 1867079244470271016968657, 18925622410535477364044224, 661055997069894588536881, 1170680936235441952935728, 165263999267473647134225, 490864125728828550933664, 283488, 6816, 4800, 24608, 49184, 67264, 239168, 576928, 198592, 993568, 1987139, 13980977, 90773548282293031746048, 3495249, 6584184968170329328, 873809, 1469728653971814544, 218449, 88448938016502768, 54609, 2367191398619742832, 13649, 2261212560049694384, 3409, 3163092935047937296, 849, 144, 209, 2095281723005353200, 49, 6784])
def s1 : ES := eval% nxt 24000 13 s0
set_option maxHeartbeats 0 in
def sc1 : PLift (ck 24000 s0 s1 = true) := ⟨by decide +kernel⟩
def s2 : ES := eval% nxt 24000 28 s1
set_option maxHeartbeats 0 in
def sc2 : PLift (ck 24000 s1 s2 = true) := ⟨by decide +kernel⟩
def s3 : ES := eval% nxt 24000 26 s2
set_option maxHeartbeats 0 in
def sc3 : PLift (ck 24000 s2 s3 = true) := ⟨by decide +kernel⟩
def s4 : ES := eval% nxt 24000 16 s3
set_option maxHeartbeats 0 in
def sc4 : PLift (ck 24000 s3 s4 = true) := ⟨by decide +kernel⟩
def s5 : ES := eval% nxt 24000 14 s4
set_option maxHeartbeats 0 in
def sc5 : PLift (ck 24000 s4 s5 = true) := ⟨by decide +kernel⟩
def s6 : ES := eval% nxt 24000 15 s5
set_option maxHeartbeats 0 in
def sc6 : PLift (ck 24000 s5 s6 = true) := ⟨by decide +kernel⟩
def s7 : ES := eval% nxt 24000 12 s6
set_option maxHeartbeats 0 in
def sc7 : PLift (ck 24000 s6 s7 = true) := ⟨by decide +kernel⟩
def s8 : ES := eval% nxt 24000 18 s7
set_option maxHeartbeats 0 in
def sc8 : PLift (ck 24000 s7 s8 = true) := ⟨by decide +kernel⟩
def s9 : ES := eval% nxt 24000 35 s8
set_option maxHeartbeats 0 in
def sc9 : PLift (ck 24000 s8 s9 = true) := ⟨by decide +kernel⟩
def s10 : ES := eval% nxt 24000 45 s9
set_option maxHeartbeats 0 in
def sc10 : PLift (ck 24000 s9 s10 = true) := ⟨by decide +kernel⟩
def s11 : ES := eval% nxt 24000 24 s10
set_option maxHeartbeats 0 in
def sc11 : PLift (ck 24000 s10 s11 = true) := ⟨by decide +kernel⟩
def s12 : ES := eval% nxt 24000 41 s11
set_option maxHeartbeats 0 in
def sc12 : PLift (ck 24000 s11 s12 = true) := ⟨by decide +kernel⟩
def s13 : ES := eval% nxt 24000 18 s12
set_option maxHeartbeats 0 in
def sc13 : PLift (ck 24000 s12 s13 = true) := ⟨by decide +kernel⟩
def s14 : ES := eval% nxt 24000 25 s13
set_option maxHeartbeats 0 in
def sc14 : PLift (ck 24000 s13 s14 = true) := ⟨by decide +kernel⟩
def s15 : ES := eval% nxt 24000 8 s14
set_option maxHeartbeats 0 in
def sc15 : PLift (ck 24000 s14 s15 = true) := ⟨by decide +kernel⟩
def s16 : ES := eval% nxt 24000 29 s15
set_option maxHeartbeats 0 in
def sc16 : PLift (ck 24000 s15 s16 = true) := ⟨by decide +kernel⟩
def s17 : ES := eval% nxt 24000 18 s16
set_option maxHeartbeats 0 in
def sc17 : PLift (ck 24000 s16 s17 = true) := ⟨by decide +kernel⟩
def s18 : ES := eval% nxt 24000 8 s17
set_option maxHeartbeats 0 in
def sc18 : PLift (ck 24000 s17 s18 = true) := ⟨by decide +kernel⟩
def s19 : ES := eval% nxt 24000 46 s18
set_option maxHeartbeats 0 in
def sc19 : PLift (ck 24000 s18 s19 = true) := ⟨by decide +kernel⟩
def s20 : ES := eval% nxt 24000 20 s19
set_option maxHeartbeats 0 in
def sc20 : PLift (ck 24000 s19 s20 = true) := ⟨by decide +kernel⟩
def s21 : ES := eval% nxt 24000 2 s20
set_option maxHeartbeats 0 in
def sc21 : PLift (ck 24000 s20 s21 = true) := ⟨by decide +kernel⟩
def s22 : ES := eval% nxt 24000 11 s21
set_option maxHeartbeats 0 in
def sc22 : PLift (ck 24000 s21 s22 = true) := ⟨by decide +kernel⟩
def s23 : ES := eval% nxt 24000 10 s22
set_option maxHeartbeats 0 in
def sc23 : PLift (ck 24000 s22 s23 = true) := ⟨by decide +kernel⟩
def s24 : ES := eval% nxt 24000 42 s23
set_option maxHeartbeats 0 in
def sc24 : PLift (ck 24000 s23 s24 = true) := ⟨by decide +kernel⟩
def s25 : ES := eval% nxt 24000 61 s24
set_option maxHeartbeats 0 in
def sc25 : PLift (ck 24000 s24 s25 = true) := ⟨by decide +kernel⟩
def s26 : ES := eval% nxt 24000 27 s25
set_option maxHeartbeats 0 in
def sc26 : PLift (ck 24000 s25 s26 = true) := ⟨by decide +kernel⟩
def s27 : ES := eval% nxt 24000 11 s26
set_option maxHeartbeats 0 in
def sc27 : PLift (ck 24000 s26 s27 = true) := ⟨by decide +kernel⟩
def s28 : ES := eval% nxt 24000 17 s27
set_option maxHeartbeats 0 in
def sc28 : PLift (ck 24000 s27 s28 = true) := ⟨by decide +kernel⟩
def s29 : ES := eval% nxt 24000 26 s28
set_option maxHeartbeats 0 in
def sc29 : PLift (ck 24000 s28 s29 = true) := ⟨by decide +kernel⟩
def s30 : ES := eval% nxt 24000 24 s29
set_option maxHeartbeats 0 in
def sc30 : PLift (ck 24000 s29 s30 = true) := ⟨by decide +kernel⟩
def s31 : ES := eval% nxt 24000 10 s30
set_option maxHeartbeats 0 in
def sc31 : PLift (ck 24000 s30 s31 = true) := ⟨by decide +kernel⟩
def s32 : ES := eval% nxt 24000 18 s31
set_option maxHeartbeats 0 in
def sc32 : PLift (ck 24000 s31 s32 = true) := ⟨by decide +kernel⟩
def s33 : ES := eval% nxt 24000 52 s32
set_option maxHeartbeats 0 in
def sc33 : PLift (ck 24000 s32 s33 = true) := ⟨by decide +kernel⟩
def s34 : ES := eval% nxt 24000 4 s33
set_option maxHeartbeats 0 in
def sc34 : PLift (ck 24000 s33 s34 = true) := ⟨by decide +kernel⟩
def s35 : ES := eval% nxt 24000 32 s34
set_option maxHeartbeats 0 in
def sc35 : PLift (ck 24000 s34 s35 = true) := ⟨by decide +kernel⟩
def s36 : ES := eval% nxt 24000 31 s35
set_option maxHeartbeats 0 in
def sc36 : PLift (ck 24000 s35 s36 = true) := ⟨by decide +kernel⟩
def s37 : ES := eval% nxt 24000 16 s36
set_option maxHeartbeats 0 in
def sc37 : PLift (ck 24000 s36 s37 = true) := ⟨by decide +kernel⟩
def s38 : ES := eval% nxt 24000 21 s37
set_option maxHeartbeats 0 in
def sc38 : PLift (ck 24000 s37 s38 = true) := ⟨by decide +kernel⟩
def s39 : ES := eval% nxt 24000 16 s38
set_option maxHeartbeats 0 in
def sc39 : PLift (ck 24000 s38 s39 = true) := ⟨by decide +kernel⟩
def s40 : ES := eval% nxt 24000 16 s39
set_option maxHeartbeats 0 in
def sc40 : PLift (ck 24000 s39 s40 = true) := ⟨by decide +kernel⟩
def s41 : ES := eval% nxt 24000 21 s40
set_option maxHeartbeats 0 in
def sc41 : PLift (ck 24000 s40 s41 = true) := ⟨by decide +kernel⟩
def s42 : ES := eval% nxt 24000 41 s41
set_option maxHeartbeats 0 in
def sc42 : PLift (ck 24000 s41 s42 = true) := ⟨by decide +kernel⟩
def s43 : ES := eval% nxt 24000 6 s42
set_option maxHeartbeats 0 in
def sc43 : PLift (ck 24000 s42 s43 = true) := ⟨by decide +kernel⟩
def s44 : ES := eval% nxt 24000 22 s43
set_option maxHeartbeats 0 in
def sc44 : PLift (ck 24000 s43 s44 = true) := ⟨by decide +kernel⟩
def s45 : ES := eval% nxt 24000 21 s44
set_option maxHeartbeats 0 in
def sc45 : PLift (ck 24000 s44 s45 = true) := ⟨by decide +kernel⟩
def s46 : ES := eval% nxt 24000 13 s45
set_option maxHeartbeats 0 in
def sc46 : PLift (ck 24000 s45 s46 = true) := ⟨by decide +kernel⟩
def s47 : ES := eval% nxt 24000 33 s46
set_option maxHeartbeats 0 in
def sc47 : PLift (ck 24000 s46 s47 = true) := ⟨by decide +kernel⟩
def s48 : ES := eval% nxt 24000 39 s47
set_option maxHeartbeats 0 in
def sc48 : PLift (ck 24000 s47 s48 = true) := ⟨by decide +kernel⟩
def s49 : ES := eval% nxt 24000 25 s48
set_option maxHeartbeats 0 in
def sc49 : PLift (ck 24000 s48 s49 = true) := ⟨by decide +kernel⟩
def s50 : ES := eval% nxt 24000 16 s49
set_option maxHeartbeats 0 in
def sc50 : PLift (ck 24000 s49 s50 = true) := ⟨by decide +kernel⟩
def s51 : ES := eval% nxt 24000 17 s50
set_option maxHeartbeats 0 in
def sc51 : PLift (ck 24000 s50 s51 = true) := ⟨by decide +kernel⟩
def s52 : ES := eval% nxt 24000 93 s51
set_option maxHeartbeats 0 in
def sc52 : PLift (ck 24000 s51 s52 = true) := ⟨by decide +kernel⟩
def s53 : ES := eval% nxt 24000 9 s52
set_option maxHeartbeats 0 in
def sc53 : PLift (ck 24000 s52 s53 = true) := ⟨by decide +kernel⟩
def s54 : ES := eval% nxt 24000 19 s53
set_option maxHeartbeats 0 in
def sc54 : PLift (ck 24000 s53 s54 = true) := ⟨by decide +kernel⟩
def s55 : ES := eval% nxt 24000 23 s54
set_option maxHeartbeats 0 in
def sc55 : PLift (ck 24000 s54 s55 = true) := ⟨by decide +kernel⟩
def s56 : ES := eval% nxt 24000 30 s55
set_option maxHeartbeats 0 in
def sc56 : PLift (ck 24000 s55 s56 = true) := ⟨by decide +kernel⟩
def s57 : ES := eval% nxt 24000 1 s56
set_option maxHeartbeats 0 in
def sc57 : PLift (ck 24000 s56 s57 = true) := ⟨by decide +kernel⟩
def s58 : ES := eval% nxt 24000 11 s57
set_option maxHeartbeats 0 in
def sc58 : PLift (ck 24000 s57 s58 = true) := ⟨by decide +kernel⟩
def s59 : ES := eval% nxt 24000 29 s58
set_option maxHeartbeats 0 in
def sc59 : PLift (ck 24000 s58 s59 = true) := ⟨by decide +kernel⟩
def s60 : ES := eval% nxt 24000 19 s59
set_option maxHeartbeats 0 in
def sc60 : PLift (ck 24000 s59 s60 = true) := ⟨by decide +kernel⟩
def s61 : ES := eval% nxt 24000 1 s60
set_option maxHeartbeats 0 in
def sc61 : PLift (ck 24000 s60 s61 = true) := ⟨by decide +kernel⟩
def s62 : ES := eval% nxt 24000 18 s61
set_option maxHeartbeats 0 in
def sc62 : PLift (ck 24000 s61 s62 = true) := ⟨by decide +kernel⟩
def s63 : ES := eval% nxt 24000 26 s62
set_option maxHeartbeats 0 in
def sc63 : PLift (ck 24000 s62 s63 = true) := ⟨by decide +kernel⟩
def s64 : ES := eval% nxt 24000 12 s63
set_option maxHeartbeats 0 in
def sc64 : PLift (ck 24000 s63 s64 = true) := ⟨by decide +kernel⟩
def s65 : ES := eval% nxt 24000 13 s64
set_option maxHeartbeats 0 in
def sc65 : PLift (ck 24000 s64 s65 = true) := ⟨by decide +kernel⟩
def s66 : ES := eval% nxt 24000 27 s65
set_option maxHeartbeats 0 in
def sc66 : PLift (ck 24000 s65 s66 = true) := ⟨by decide +kernel⟩
def s67 : ES := eval% nxt 24000 56 s66
set_option maxHeartbeats 0 in
def sc67 : PLift (ck 24000 s66 s67 = true) := ⟨by decide +kernel⟩
def s68 : ES := eval% nxt 24000 16 s67
set_option maxHeartbeats 0 in
def sc68 : PLift (ck 24000 s67 s68 = true) := ⟨by decide +kernel⟩
def s69 : ES := eval% nxt 24000 7 s68
set_option maxHeartbeats 0 in
def sc69 : PLift (ck 24000 s68 s69 = true) := ⟨by decide +kernel⟩
def s70 : ES := eval% nxt 24000 14 s69
set_option maxHeartbeats 0 in
def sc70 : PLift (ck 24000 s69 s70 = true) := ⟨by decide +kernel⟩
def s71 : ES := eval% nxt 24000 10 s70
set_option maxHeartbeats 0 in
def sc71 : PLift (ck 24000 s70 s71 = true) := ⟨by decide +kernel⟩
def s72 : ES := eval% nxt 24000 20 s71
set_option maxHeartbeats 0 in
def sc72 : PLift (ck 24000 s71 s72 = true) := ⟨by decide +kernel⟩
def s73 : ES := eval% nxt 24000 24 s72
set_option maxHeartbeats 0 in
def sc73 : PLift (ck 24000 s72 s73 = true) := ⟨by decide +kernel⟩
def s74 : ES := eval% nxt 24000 28 s73
set_option maxHeartbeats 0 in
def sc74 : PLift (ck 24000 s73 s74 = true) := ⟨by decide +kernel⟩
def s75 : ES := eval% nxt 24000 26 s74
set_option maxHeartbeats 0 in
def sc75 : PLift (ck 24000 s74 s75 = true) := ⟨by decide +kernel⟩
def s76 : ES := eval% nxt 24000 16 s75
set_option maxHeartbeats 0 in
def sc76 : PLift (ck 24000 s75 s76 = true) := ⟨by decide +kernel⟩
def s77 : ES := eval% nxt 24000 32 s76
set_option maxHeartbeats 0 in
def sc77 : PLift (ck 24000 s76 s77 = true) := ⟨by decide +kernel⟩
def s78 : ES := eval% nxt 24000 14 s77
set_option maxHeartbeats 0 in
def sc78 : PLift (ck 24000 s77 s78 = true) := ⟨by decide +kernel⟩
def s79 : ES := eval% nxt 24000 30 s78
set_option maxHeartbeats 0 in
def sc79 : PLift (ck 24000 s78 s79 = true) := ⟨by decide +kernel⟩
def s80 : ES := eval% nxt 24000 29 s79
set_option maxHeartbeats 0 in
def sc80 : PLift (ck 24000 s79 s80 = true) := ⟨by decide +kernel⟩
def s81 : ES := eval% nxt 24000 17 s80
set_option maxHeartbeats 0 in
def sc81 : PLift (ck 24000 s80 s81 = true) := ⟨by decide +kernel⟩
def s82 : ES := eval% nxt 24000 23 s81
set_option maxHeartbeats 0 in
def sc82 : PLift (ck 24000 s81 s82 = true) := ⟨by decide +kernel⟩
def s83 : ES := eval% nxt 24000 6 s82
set_option maxHeartbeats 0 in
def sc83 : PLift (ck 24000 s82 s83 = true) := ⟨by decide +kernel⟩
def s84 : ES := eval% nxt 24000 7 s83
set_option maxHeartbeats 0 in
def sc84 : PLift (ck 24000 s83 s84 = true) := ⟨by decide +kernel⟩
def s85 : ES := eval% nxt 24000 33 s84
set_option maxHeartbeats 0 in
def sc85 : PLift (ck 24000 s84 s85 = true) := ⟨by decide +kernel⟩
def s86 : ES := eval% nxt 24000 12 s85
set_option maxHeartbeats 0 in
def sc86 : PLift (ck 24000 s85 s86 = true) := ⟨by decide +kernel⟩
def s87 : ES := eval% nxt 24000 12 s86
set_option maxHeartbeats 0 in
def sc87 : PLift (ck 24000 s86 s87 = true) := ⟨by decide +kernel⟩
def s88 : ES := eval% nxt 24000 16 s87
set_option maxHeartbeats 0 in
def sc88 : PLift (ck 24000 s87 s88 = true) := ⟨by decide +kernel⟩
def s89 : ES := eval% nxt 24000 24 s88
set_option maxHeartbeats 0 in
def sc89 : PLift (ck 24000 s88 s89 = true) := ⟨by decide +kernel⟩
def s90 : ES := eval% nxt 24000 49 s89
set_option maxHeartbeats 0 in
def sc90 : PLift (ck 24000 s89 s90 = true) := ⟨by decide +kernel⟩
def s91 : ES := eval% nxt 24000 14 s90
set_option maxHeartbeats 0 in
def sc91 : PLift (ck 24000 s90 s91 = true) := ⟨by decide +kernel⟩
def s92 : ES := eval% nxt 24000 27 s91
set_option maxHeartbeats 0 in
def sc92 : PLift (ck 24000 s91 s92 = true) := ⟨by decide +kernel⟩
def s93 : ES := eval% nxt 24000 49 s92
set_option maxHeartbeats 0 in
def sc93 : PLift (ck 24000 s92 s93 = true) := ⟨by decide +kernel⟩
def s94 : ES := eval% nxt 24000 18 s93
set_option maxHeartbeats 0 in
def sc94 : PLift (ck 24000 s93 s94 = true) := ⟨by decide +kernel⟩
def s95 : ES := eval% nxt 24000 12 s94
set_option maxHeartbeats 0 in
def sc95 : PLift (ck 24000 s94 s95 = true) := ⟨by decide +kernel⟩
def s96 : ES := eval% nxt 24000 17 s95
set_option maxHeartbeats 0 in
def sc96 : PLift (ck 24000 s95 s96 = true) := ⟨by decide +kernel⟩
def s97 : ES := eval% nxt 24000 30 s96
set_option maxHeartbeats 0 in
def sc97 : PLift (ck 24000 s96 s97 = true) := ⟨by decide +kernel⟩
def s98 : ES := eval% nxt 24000 23 s97
set_option maxHeartbeats 0 in
def sc98 : PLift (ck 24000 s97 s98 = true) := ⟨by decide +kernel⟩
def s99 : ES := eval% nxt 24000 26 s98
set_option maxHeartbeats 0 in
def sc99 : PLift (ck 24000 s98 s99 = true) := ⟨by decide +kernel⟩
def s100 : ES := eval% nxt 24000 56 s99
set_option maxHeartbeats 0 in
def sc100 : PLift (ck 24000 s99 s100 = true) := ⟨by decide +kernel⟩
def s101 : ES := eval% nxt 24000 32 s100
set_option maxHeartbeats 0 in
def sc101 : PLift (ck 24000 s100 s101 = true) := ⟨by decide +kernel⟩
def s102 : ES := eval% nxt 24000 31 s101
set_option maxHeartbeats 0 in
def sc102 : PLift (ck 24000 s101 s102 = true) := ⟨by decide +kernel⟩
def s103 : ES := eval% nxt 24000 15 s102
set_option maxHeartbeats 0 in
def sc103 : PLift (ck 24000 s102 s103 = true) := ⟨by decide +kernel⟩
def s104 : ES := eval% nxt 24000 15 s103
set_option maxHeartbeats 0 in
def sc104 : PLift (ck 24000 s103 s104 = true) := ⟨by decide +kernel⟩
def s105 : ES := eval% nxt 24000 30 s104
set_option maxHeartbeats 0 in
def sc105 : PLift (ck 24000 s104 s105 = true) := ⟨by decide +kernel⟩
def s106 : ES := eval% nxt 24000 8 s105
set_option maxHeartbeats 0 in
def sc106 : PLift (ck 24000 s105 s106 = true) := ⟨by decide +kernel⟩
def s107 : ES := eval% nxt 24000 20 s106
set_option maxHeartbeats 0 in
def sc107 : PLift (ck 24000 s106 s107 = true) := ⟨by decide +kernel⟩
def s108 : ES := eval% nxt 24000 60 s107
set_option maxHeartbeats 0 in
def sc108 : PLift (ck 24000 s107 s108 = true) := ⟨by decide +kernel⟩
def s109 : ES := eval% nxt 24000 32 s108
set_option maxHeartbeats 0 in
def sc109 : PLift (ck 24000 s108 s109 = true) := ⟨by decide +kernel⟩
def s110 : ES := eval% nxt 24000 19 s109
set_option maxHeartbeats 0 in
def sc110 : PLift (ck 24000 s109 s110 = true) := ⟨by decide +kernel⟩
def s111 : ES := eval% nxt 24000 31 s110
set_option maxHeartbeats 0 in
def sc111 : PLift (ck 24000 s110 s111 = true) := ⟨by decide +kernel⟩
def s112 : ES := eval% nxt 24000 27 s111
set_option maxHeartbeats 0 in
def sc112 : PLift (ck 24000 s111 s112 = true) := ⟨by decide +kernel⟩
def s113 : ES := eval% nxt 24000 30 s112
set_option maxHeartbeats 0 in
def sc113 : PLift (ck 24000 s112 s113 = true) := ⟨by decide +kernel⟩
def s114 : ES := eval% nxt 24000 14 s113
set_option maxHeartbeats 0 in
def sc114 : PLift (ck 24000 s113 s114 = true) := ⟨by decide +kernel⟩
def s115 : ES := eval% nxt 24000 17 s114
set_option maxHeartbeats 0 in
def sc115 : PLift (ck 24000 s114 s115 = true) := ⟨by decide +kernel⟩
def s116 : ES := eval% nxt 24000 19 s115
set_option maxHeartbeats 0 in
def sc116 : PLift (ck 24000 s115 s116 = true) := ⟨by decide +kernel⟩
def s117 : ES := eval% nxt 24000 19 s116
set_option maxHeartbeats 0 in
def sc117 : PLift (ck 24000 s116 s117 = true) := ⟨by decide +kernel⟩
def s118 : ES := eval% nxt 24000 20 s117
set_option maxHeartbeats 0 in
def sc118 : PLift (ck 24000 s117 s118 = true) := ⟨by decide +kernel⟩
def s119 : ES := eval% nxt 24000 15 s118
set_option maxHeartbeats 0 in
def sc119 : PLift (ck 24000 s118 s119 = true) := ⟨by decide +kernel⟩
def s120 : ES := eval% nxt 24000 50 s119
set_option maxHeartbeats 0 in
def sc120 : PLift (ck 24000 s119 s120 = true) := ⟨by decide +kernel⟩
def s121 : ES := eval% nxt 24000 13 s120
set_option maxHeartbeats 0 in
def sc121 : PLift (ck 24000 s120 s121 = true) := ⟨by decide +kernel⟩
def s122 : ES := eval% nxt 24000 17 s121
set_option maxHeartbeats 0 in
def sc122 : PLift (ck 24000 s121 s122 = true) := ⟨by decide +kernel⟩
def s123 : ES := eval% nxt 24000 28 s122
set_option maxHeartbeats 0 in
def sc123 : PLift (ck 24000 s122 s123 = true) := ⟨by decide +kernel⟩
def s124 : ES := eval% nxt 24000 13 s123
set_option maxHeartbeats 0 in
def sc124 : PLift (ck 24000 s123 s124 = true) := ⟨by decide +kernel⟩
def s125 : ES := eval% nxt 24000 19 s124
set_option maxHeartbeats 0 in
def sc125 : PLift (ck 24000 s124 s125 = true) := ⟨by decide +kernel⟩
def s126 : ES := eval% nxt 24000 9 s125
set_option maxHeartbeats 0 in
def sc126 : PLift (ck 24000 s125 s126 = true) := ⟨by decide +kernel⟩
def s127 : ES := eval% nxt 24000 23 s126
set_option maxHeartbeats 0 in
def sc127 : PLift (ck 24000 s126 s127 = true) := ⟨by decide +kernel⟩
def s128 : ES := eval% nxt 24000 20 s127
set_option maxHeartbeats 0 in
def sc128 : PLift (ck 24000 s127 s128 = true) := ⟨by decide +kernel⟩
def s129 : ES := eval% nxt 24000 37 s128
set_option maxHeartbeats 0 in
def sc129 : PLift (ck 24000 s128 s129 = true) := ⟨by decide +kernel⟩
def s130 : ES := eval% nxt 24000 24 s129
set_option maxHeartbeats 0 in
def sc130 : PLift (ck 24000 s129 s130 = true) := ⟨by decide +kernel⟩
def s131 : ES := eval% nxt 24000 29 s130
set_option maxHeartbeats 0 in
def sc131 : PLift (ck 24000 s130 s131 = true) := ⟨by decide +kernel⟩
def s132 : ES := eval% nxt 24000 7 s131
set_option maxHeartbeats 0 in
def sc132 : PLift (ck 24000 s131 s132 = true) := ⟨by decide +kernel⟩
def s133 : ES := eval% nxt 24000 22 s132
set_option maxHeartbeats 0 in
def sc133 : PLift (ck 24000 s132 s133 = true) := ⟨by decide +kernel⟩
def s134 : ES := eval% nxt 24000 18 s133
set_option maxHeartbeats 0 in
def sc134 : PLift (ck 24000 s133 s134 = true) := ⟨by decide +kernel⟩
def s135 : ES := eval% nxt 24000 9 s134
set_option maxHeartbeats 0 in
def sc135 : PLift (ck 24000 s134 s135 = true) := ⟨by decide +kernel⟩
def s136 : ES := eval% nxt 24000 12 s135
set_option maxHeartbeats 0 in
def sc136 : PLift (ck 24000 s135 s136 = true) := ⟨by decide +kernel⟩
def s137 : ES := eval% nxt 24000 6 s136
set_option maxHeartbeats 0 in
def sc137 : PLift (ck 24000 s136 s137 = true) := ⟨by decide +kernel⟩
def s138 : ES := eval% nxt 24000 14 s137
set_option maxHeartbeats 0 in
def sc138 : PLift (ck 24000 s137 s138 = true) := ⟨by decide +kernel⟩
def s139 : ES := eval% nxt 24000 8 s138
set_option maxHeartbeats 0 in
def sc139 : PLift (ck 24000 s138 s139 = true) := ⟨by decide +kernel⟩
def s140 : ES := eval% nxt 24000 44 s139
set_option maxHeartbeats 0 in
def sc140 : PLift (ck 24000 s139 s140 = true) := ⟨by decide +kernel⟩
def s141 : ES := eval% nxt 24000 12 s140
set_option maxHeartbeats 0 in
def sc141 : PLift (ck 24000 s140 s141 = true) := ⟨by decide +kernel⟩
def s142 : ES := eval% nxt 24000 24 s141
set_option maxHeartbeats 0 in
def sc142 : PLift (ck 24000 s141 s142 = true) := ⟨by decide +kernel⟩
def s143 : ES := eval% nxt 24000 21 s142
set_option maxHeartbeats 0 in
def sc143 : PLift (ck 24000 s142 s143 = true) := ⟨by decide +kernel⟩
def s144 : ES := eval% nxt 24000 14 s143
set_option maxHeartbeats 0 in
def sc144 : PLift (ck 24000 s143 s144 = true) := ⟨by decide +kernel⟩
def s145 : ES := eval% nxt 24000 8 s144
set_option maxHeartbeats 0 in
def sc145 : PLift (ck 24000 s144 s145 = true) := ⟨by decide +kernel⟩
def s146 : ES := eval% nxt 24000 23 s145
set_option maxHeartbeats 0 in
def sc146 : PLift (ck 24000 s145 s146 = true) := ⟨by decide +kernel⟩
def s147 : ES := eval% nxt 24000 70 s146
set_option maxHeartbeats 0 in
def sc147 : PLift (ck 24000 s146 s147 = true) := ⟨by decide +kernel⟩
def s148 : ES := eval% nxt 24000 4 s147
set_option maxHeartbeats 0 in
def sc148 : PLift (ck 24000 s147 s148 = true) := ⟨by decide +kernel⟩
def s149 : ES := eval% nxt 24000 21 s148
set_option maxHeartbeats 0 in
def sc149 : PLift (ck 24000 s148 s149 = true) := ⟨by decide +kernel⟩
def s150 : ES := eval% nxt 24000 31 s149
set_option maxHeartbeats 0 in
def sc150 : PLift (ck 24000 s149 s150 = true) := ⟨by decide +kernel⟩
def s151 : ES := eval% nxt 24000 41 s150
set_option maxHeartbeats 0 in
def sc151 : PLift (ck 24000 s150 s151 = true) := ⟨by decide +kernel⟩
def s152 : ES := eval% nxt 24000 30 s151
set_option maxHeartbeats 0 in
def sc152 : PLift (ck 24000 s151 s152 = true) := ⟨by decide +kernel⟩
def s153 : ES := eval% nxt 24000 21 s152
set_option maxHeartbeats 0 in
def sc153 : PLift (ck 24000 s152 s153 = true) := ⟨by decide +kernel⟩
def s154 : ES := eval% nxt 24000 25 s153
set_option maxHeartbeats 0 in
def sc154 : PLift (ck 24000 s153 s154 = true) := ⟨by decide +kernel⟩
def s155 : ES := eval% nxt 24000 11 s154
set_option maxHeartbeats 0 in
def sc155 : PLift (ck 24000 s154 s155 = true) := ⟨by decide +kernel⟩
def s156 : ES := eval% nxt 24000 14 s155
set_option maxHeartbeats 0 in
def sc156 : PLift (ck 24000 s155 s156 = true) := ⟨by decide +kernel⟩
def s157 : ES := eval% nxt 24000 63 s156
set_option maxHeartbeats 0 in
def sc157 : PLift (ck 24000 s156 s157 = true) := ⟨by decide +kernel⟩
def s158 : ES := eval% nxt 24000 17 s157
set_option maxHeartbeats 0 in
def sc158 : PLift (ck 24000 s157 s158 = true) := ⟨by decide +kernel⟩
def s159 : ES := eval% nxt 24000 33 s158
set_option maxHeartbeats 0 in
def sc159 : PLift (ck 24000 s158 s159 = true) := ⟨by decide +kernel⟩
def s160 : ES := eval% nxt 24000 34 s159
set_option maxHeartbeats 0 in
def sc160 : PLift (ck 24000 s159 s160 = true) := ⟨by decide +kernel⟩
def s161 : ES := eval% nxt 24000 24 s160
set_option maxHeartbeats 0 in
def sc161 : PLift (ck 24000 s160 s161 = true) := ⟨by decide +kernel⟩
def s162 : ES := eval% nxt 24000 4 s161
set_option maxHeartbeats 0 in
def sc162 : PLift (ck 24000 s161 s162 = true) := ⟨by decide +kernel⟩
def s163 : ES := eval% nxt 24000 14 s162
set_option maxHeartbeats 0 in
def sc163 : PLift (ck 24000 s162 s163 = true) := ⟨by decide +kernel⟩
def s164 : ES := eval% nxt 24000 32 s163
set_option maxHeartbeats 0 in
def sc164 : PLift (ck 24000 s163 s164 = true) := ⟨by decide +kernel⟩
def s165 : ES := eval% nxt 24000 34 s164
set_option maxHeartbeats 0 in
def sc165 : PLift (ck 24000 s164 s165 = true) := ⟨by decide +kernel⟩
def s166 : ES := eval% nxt 24000 14 s165
set_option maxHeartbeats 0 in
def sc166 : PLift (ck 24000 s165 s166 = true) := ⟨by decide +kernel⟩
def s167 : ES := eval% nxt 24000 3 s166
set_option maxHeartbeats 0 in
def sc167 : PLift (ck 24000 s166 s167 = true) := ⟨by decide +kernel⟩
def s168 : ES := eval% nxt 24000 29 s167
set_option maxHeartbeats 0 in
def sc168 : PLift (ck 24000 s167 s168 = true) := ⟨by decide +kernel⟩
def s169 : ES := eval% nxt 24000 15 s168
set_option maxHeartbeats 0 in
def sc169 : PLift (ck 24000 s168 s169 = true) := ⟨by decide +kernel⟩
def s170 : ES := eval% nxt 24000 8 s169
set_option maxHeartbeats 0 in
def sc170 : PLift (ck 24000 s169 s170 = true) := ⟨by decide +kernel⟩
def s171 : ES := eval% nxt 24000 16 s170
set_option maxHeartbeats 0 in
def sc171 : PLift (ck 24000 s170 s171 = true) := ⟨by decide +kernel⟩
def s172 : ES := eval% nxt 24000 31 s171
set_option maxHeartbeats 0 in
def sc172 : PLift (ck 24000 s171 s172 = true) := ⟨by decide +kernel⟩
def s173 : ES := eval% nxt 24000 9 s172
set_option maxHeartbeats 0 in
def sc173 : PLift (ck 24000 s172 s173 = true) := ⟨by decide +kernel⟩
def s174 : ES := eval% nxt 24000 37 s173
set_option maxHeartbeats 0 in
def sc174 : PLift (ck 24000 s173 s174 = true) := ⟨by decide +kernel⟩
def s175 : ES := eval% nxt 24000 4 s174
set_option maxHeartbeats 0 in
def sc175 : PLift (ck 24000 s174 s175 = true) := ⟨by decide +kernel⟩
def s176 : ES := eval% nxt 24000 19 s175
set_option maxHeartbeats 0 in
def sc176 : PLift (ck 24000 s175 s176 = true) := ⟨by decide +kernel⟩
def s177 : ES := eval% nxt 24000 11 s176
set_option maxHeartbeats 0 in
def sc177 : PLift (ck 24000 s176 s177 = true) := ⟨by decide +kernel⟩
def s178 : ES := eval% nxt 24000 87 s177
set_option maxHeartbeats 0 in
def sc178 : PLift (ck 24000 s177 s178 = true) := ⟨by decide +kernel⟩
def s179 : ES := eval% nxt 24000 46 s178
set_option maxHeartbeats 0 in
def sc179 : PLift (ck 24000 s178 s179 = true) := ⟨by decide +kernel⟩
def s180 : ES := eval% nxt 24000 17 s179
set_option maxHeartbeats 0 in
def sc180 : PLift (ck 24000 s179 s180 = true) := ⟨by decide +kernel⟩
def s181 : ES := eval% nxt 24000 6 s180
set_option maxHeartbeats 0 in
def sc181 : PLift (ck 24000 s180 s181 = true) := ⟨by decide +kernel⟩
def s182 : ES := eval% nxt 24000 48 s181
set_option maxHeartbeats 0 in
def sc182 : PLift (ck 24000 s181 s182 = true) := ⟨by decide +kernel⟩
def s183 : ES := eval% nxt 24000 23 s182
set_option maxHeartbeats 0 in
def sc183 : PLift (ck 24000 s182 s183 = true) := ⟨by decide +kernel⟩
def s184 : ES := eval% nxt 24000 23 s183
set_option maxHeartbeats 0 in
def sc184 : PLift (ck 24000 s183 s184 = true) := ⟨by decide +kernel⟩
def s185 : ES := eval% nxt 24000 32 s184
set_option maxHeartbeats 0 in
def sc185 : PLift (ck 24000 s184 s185 = true) := ⟨by decide +kernel⟩
def s186 : ES := eval% nxt 24000 40 s185
set_option maxHeartbeats 0 in
def sc186 : PLift (ck 24000 s185 s186 = true) := ⟨by decide +kernel⟩
def s187 : ES := eval% nxt 24000 19 s186
set_option maxHeartbeats 0 in
def sc187 : PLift (ck 24000 s186 s187 = true) := ⟨by decide +kernel⟩
def s188 : ES := eval% nxt 24000 31 s187
set_option maxHeartbeats 0 in
def sc188 : PLift (ck 24000 s187 s188 = true) := ⟨by decide +kernel⟩
def s189 : ES := eval% nxt 24000 26 s188
set_option maxHeartbeats 0 in
def sc189 : PLift (ck 24000 s188 s189 = true) := ⟨by decide +kernel⟩
def s190 : ES := eval% nxt 24000 26 s189
set_option maxHeartbeats 0 in
def sc190 : PLift (ck 24000 s189 s190 = true) := ⟨by decide +kernel⟩
def s191 : ES := eval% nxt 24000 16 s190
set_option maxHeartbeats 0 in
def sc191 : PLift (ck 24000 s190 s191 = true) := ⟨by decide +kernel⟩
def s192 : ES := eval% nxt 24000 16 s191
set_option maxHeartbeats 0 in
def sc192 : PLift (ck 24000 s191 s192 = true) := ⟨by decide +kernel⟩
def s193 : ES := eval% nxt 24000 19 s192
set_option maxHeartbeats 0 in
def sc193 : PLift (ck 24000 s192 s193 = true) := ⟨by decide +kernel⟩
def s194 : ES := eval% nxt 24000 14 s193
set_option maxHeartbeats 0 in
def sc194 : PLift (ck 24000 s193 s194 = true) := ⟨by decide +kernel⟩
def s195 : ES := eval% nxt 24000 17 s194
set_option maxHeartbeats 0 in
def sc195 : PLift (ck 24000 s194 s195 = true) := ⟨by decide +kernel⟩
def s196 : ES := eval% nxt 24000 1 s195
set_option maxHeartbeats 0 in
def sc196 : PLift (ck 24000 s195 s196 = true) := ⟨by decide +kernel⟩
def s197 : ES := eval% nxt 24000 8 s196
set_option maxHeartbeats 0 in
def sc197 : PLift (ck 24000 s196 s197 = true) := ⟨by decide +kernel⟩
def s198 : ES := eval% nxt 24000 34 s197
set_option maxHeartbeats 0 in
def sc198 : PLift (ck 24000 s197 s198 = true) := ⟨by decide +kernel⟩
def s199 : ES := eval% nxt 24000 19 s198
set_option maxHeartbeats 0 in
def sc199 : PLift (ck 24000 s198 s199 = true) := ⟨by decide +kernel⟩
def s200 : ES := eval% nxt 24000 12 s199
set_option maxHeartbeats 0 in
def sc200 : PLift (ck 24000 s199 s200 = true) := ⟨by decide +kernel⟩
def s201 : ES := eval% nxt 24000 14 s200
set_option maxHeartbeats 0 in
def sc201 : PLift (ck 24000 s200 s201 = true) := ⟨by decide +kernel⟩
def s202 : ES := eval% nxt 24000 45 s201
set_option maxHeartbeats 0 in
def sc202 : PLift (ck 24000 s201 s202 = true) := ⟨by decide +kernel⟩
def s203 : ES := eval% nxt 24000 29 s202
set_option maxHeartbeats 0 in
def sc203 : PLift (ck 24000 s202 s203 = true) := ⟨by decide +kernel⟩
def s204 : ES := eval% nxt 24000 15 s203
set_option maxHeartbeats 0 in
def sc204 : PLift (ck 24000 s203 s204 = true) := ⟨by decide +kernel⟩
def s205 : ES := eval% nxt 24000 23 s204
set_option maxHeartbeats 0 in
def sc205 : PLift (ck 24000 s204 s205 = true) := ⟨by decide +kernel⟩
def s206 : ES := eval% nxt 24000 24 s205
set_option maxHeartbeats 0 in
def sc206 : PLift (ck 24000 s205 s206 = true) := ⟨by decide +kernel⟩
def s207 : ES := eval% nxt 24000 22 s206
set_option maxHeartbeats 0 in
def sc207 : PLift (ck 24000 s206 s207 = true) := ⟨by decide +kernel⟩
def s208 : ES := eval% nxt 24000 14 s207
set_option maxHeartbeats 0 in
def sc208 : PLift (ck 24000 s207 s208 = true) := ⟨by decide +kernel⟩
def s209 : ES := eval% nxt 24000 8 s208
set_option maxHeartbeats 0 in
def sc209 : PLift (ck 24000 s208 s209 = true) := ⟨by decide +kernel⟩
def s210 : ES := eval% nxt 24000 34 s209
set_option maxHeartbeats 0 in
def sc210 : PLift (ck 24000 s209 s210 = true) := ⟨by decide +kernel⟩
def s211 : ES := eval% nxt 24000 34 s210
set_option maxHeartbeats 0 in
def sc211 : PLift (ck 24000 s210 s211 = true) := ⟨by decide +kernel⟩
def s212 : ES := eval% nxt 24000 16 s211
set_option maxHeartbeats 0 in
def sc212 : PLift (ck 24000 s211 s212 = true) := ⟨by decide +kernel⟩
def s213 : ES := eval% nxt 24000 17 s212
set_option maxHeartbeats 0 in
def sc213 : PLift (ck 24000 s212 s213 = true) := ⟨by decide +kernel⟩
def s214 : ES := eval% nxt 24000 16 s213
set_option maxHeartbeats 0 in
def sc214 : PLift (ck 24000 s213 s214 = true) := ⟨by decide +kernel⟩
def s215 : ES := eval% nxt 24000 25 s214
set_option maxHeartbeats 0 in
def sc215 : PLift (ck 24000 s214 s215 = true) := ⟨by decide +kernel⟩
def s216 : ES := eval% nxt 24000 23 s215
set_option maxHeartbeats 0 in
def sc216 : PLift (ck 24000 s215 s216 = true) := ⟨by decide +kernel⟩
def s217 : ES := eval% nxt 24000 19 s216
set_option maxHeartbeats 0 in
def sc217 : PLift (ck 24000 s216 s217 = true) := ⟨by decide +kernel⟩
def s218 : ES := eval% nxt 24000 13 s217
set_option maxHeartbeats 0 in
def sc218 : PLift (ck 24000 s217 s218 = true) := ⟨by decide +kernel⟩
def s219 : ES := eval% nxt 24000 40 s218
set_option maxHeartbeats 0 in
def sc219 : PLift (ck 24000 s218 s219 = true) := ⟨by decide +kernel⟩
def s220 : ES := eval% nxt 24000 2 s219
set_option maxHeartbeats 0 in
def sc220 : PLift (ck 24000 s219 s220 = true) := ⟨by decide +kernel⟩
def s221 : ES := eval% nxt 24000 46 s220
set_option maxHeartbeats 0 in
def sc221 : PLift (ck 24000 s220 s221 = true) := ⟨by decide +kernel⟩
def s222 : ES := eval% nxt 24000 7 s221
set_option maxHeartbeats 0 in
def sc222 : PLift (ck 24000 s221 s222 = true) := ⟨by decide +kernel⟩
def s223 : ES := eval% nxt 24000 92 s222
set_option maxHeartbeats 0 in
def sc223 : PLift (ck 24000 s222 s223 = true) := ⟨by decide +kernel⟩
def s224 : ES := eval% nxt 24000 26 s223
set_option maxHeartbeats 0 in
def sc224 : PLift (ck 24000 s223 s224 = true) := ⟨by decide +kernel⟩
def s225 : ES := eval% nxt 24000 10 s224
set_option maxHeartbeats 0 in
def sc225 : PLift (ck 24000 s224 s225 = true) := ⟨by decide +kernel⟩
def s226 : ES := eval% nxt 24000 14 s225
set_option maxHeartbeats 0 in
def sc226 : PLift (ck 24000 s225 s226 = true) := ⟨by decide +kernel⟩
def s227 : ES := eval% nxt 24000 16 s226
set_option maxHeartbeats 0 in
def sc227 : PLift (ck 24000 s226 s227 = true) := ⟨by decide +kernel⟩
def s228 : ES := eval% nxt 24000 17 s227
set_option maxHeartbeats 0 in
def sc228 : PLift (ck 24000 s227 s228 = true) := ⟨by decide +kernel⟩
def s229 : ES := eval% nxt 24000 20 s228
set_option maxHeartbeats 0 in
def sc229 : PLift (ck 24000 s228 s229 = true) := ⟨by decide +kernel⟩
def s230 : ES := eval% nxt 24000 23 s229
set_option maxHeartbeats 0 in
def sc230 : PLift (ck 24000 s229 s230 = true) := ⟨by decide +kernel⟩
def s231 : ES := eval% nxt 24000 14 s230
set_option maxHeartbeats 0 in
def sc231 : PLift (ck 24000 s230 s231 = true) := ⟨by decide +kernel⟩
def s232 : ES := eval% nxt 24000 22 s231
set_option maxHeartbeats 0 in
def sc232 : PLift (ck 24000 s231 s232 = true) := ⟨by decide +kernel⟩
def s233 : ES := eval% nxt 24000 15 s232
set_option maxHeartbeats 0 in
def sc233 : PLift (ck 24000 s232 s233 = true) := ⟨by decide +kernel⟩
def s234 : ES := eval% nxt 24000 25 s233
set_option maxHeartbeats 0 in
def sc234 : PLift (ck 24000 s233 s234 = true) := ⟨by decide +kernel⟩
def s235 : ES := eval% nxt 24000 7 s234
set_option maxHeartbeats 0 in
def sc235 : PLift (ck 24000 s234 s235 = true) := ⟨by decide +kernel⟩
def s236 : ES := eval% nxt 24000 14 s235
set_option maxHeartbeats 0 in
def sc236 : PLift (ck 24000 s235 s236 = true) := ⟨by decide +kernel⟩
def s237 : ES := eval% nxt 24000 2 s236
set_option maxHeartbeats 0 in
def sc237 : PLift (ck 24000 s236 s237 = true) := ⟨by decide +kernel⟩
def s238 : ES := eval% nxt 24000 11 s237
set_option maxHeartbeats 0 in
def sc238 : PLift (ck 24000 s237 s238 = true) := ⟨by decide +kernel⟩
def s239 : ES := eval% nxt 24000 22 s238
set_option maxHeartbeats 0 in
def sc239 : PLift (ck 24000 s238 s239 = true) := ⟨by decide +kernel⟩
def s240 : ES := eval% nxt 24000 18 s239
set_option maxHeartbeats 0 in
def sc240 : PLift (ck 24000 s239 s240 = true) := ⟨by decide +kernel⟩
def s241 : ES := eval% nxt 24000 39 s240
set_option maxHeartbeats 0 in
def sc241 : PLift (ck 24000 s240 s241 = true) := ⟨by decide +kernel⟩
def s242 : ES := eval% nxt 24000 19 s241
set_option maxHeartbeats 0 in
def sc242 : PLift (ck 24000 s241 s242 = true) := ⟨by decide +kernel⟩
def s243 : ES := eval% nxt 24000 29 s242
set_option maxHeartbeats 0 in
def sc243 : PLift (ck 24000 s242 s243 = true) := ⟨by decide +kernel⟩
def s244 : ES := eval% nxt 24000 40 s243
set_option maxHeartbeats 0 in
def sc244 : PLift (ck 24000 s243 s244 = true) := ⟨by decide +kernel⟩
def s245 : ES := eval% nxt 24000 20 s244
set_option maxHeartbeats 0 in
def sc245 : PLift (ck 24000 s244 s245 = true) := ⟨by decide +kernel⟩
def s246 : ES := eval% nxt 24000 34 s245
set_option maxHeartbeats 0 in
def sc246 : PLift (ck 24000 s245 s246 = true) := ⟨by decide +kernel⟩
def s247 : ES := eval% nxt 24000 18 s246
set_option maxHeartbeats 0 in
def sc247 : PLift (ck 24000 s246 s247 = true) := ⟨by decide +kernel⟩
def s248 : ES := eval% nxt 24000 14 s247
set_option maxHeartbeats 0 in
def sc248 : PLift (ck 24000 s247 s248 = true) := ⟨by decide +kernel⟩
def s249 : ES := eval% nxt 24000 30 s248
set_option maxHeartbeats 0 in
def sc249 : PLift (ck 24000 s248 s249 = true) := ⟨by decide +kernel⟩
def s250 : ES := eval% nxt 24000 20 s249
set_option maxHeartbeats 0 in
def sc250 : PLift (ck 24000 s249 s250 = true) := ⟨by decide +kernel⟩
def s251 : ES := eval% nxt 24000 19 s250
set_option maxHeartbeats 0 in
def sc251 : PLift (ck 24000 s250 s251 = true) := ⟨by decide +kernel⟩
def s252 : ES := eval% nxt 24000 1 s251
set_option maxHeartbeats 0 in
def sc252 : PLift (ck 24000 s251 s252 = true) := ⟨by decide +kernel⟩
def s253 : ES := eval% nxt 24000 70 s252
set_option maxHeartbeats 0 in
def sc253 : PLift (ck 24000 s252 s253 = true) := ⟨by decide +kernel⟩
def s254 : ES := eval% nxt 24000 21 s253
set_option maxHeartbeats 0 in
def sc254 : PLift (ck 24000 s253 s254 = true) := ⟨by decide +kernel⟩
def s255 : ES := eval% nxt 24000 38 s254
set_option maxHeartbeats 0 in
def sc255 : PLift (ck 24000 s254 s255 = true) := ⟨by decide +kernel⟩
def s256 : ES := eval% nxt 24000 19 s255
set_option maxHeartbeats 0 in
def sc256 : PLift (ck 24000 s255 s256 = true) := ⟨by decide +kernel⟩
def s257 : ES := eval% nxt 24000 76 s256
set_option maxHeartbeats 0 in
def sc257 : PLift (ck 24000 s256 s257 = true) := ⟨by decide +kernel⟩
def s258 : ES := eval% nxt 24000 22 s257
set_option maxHeartbeats 0 in
def sc258 : PLift (ck 24000 s257 s258 = true) := ⟨by decide +kernel⟩
def s259 : ES := eval% nxt 24000 20 s258
set_option maxHeartbeats 0 in
def sc259 : PLift (ck 24000 s258 s259 = true) := ⟨by decide +kernel⟩
def s260 : ES := eval% nxt 24000 76 s259
set_option maxHeartbeats 0 in
def sc260 : PLift (ck 24000 s259 s260 = true) := ⟨by decide +kernel⟩
def s261 : ES := eval% nxt 24000 19 s260
set_option maxHeartbeats 0 in
def sc261 : PLift (ck 24000 s260 s261 = true) := ⟨by decide +kernel⟩
def s262 : ES := eval% nxt 24000 30 s261
set_option maxHeartbeats 0 in
def sc262 : PLift (ck 24000 s261 s262 = true) := ⟨by decide +kernel⟩
def s263 : ES := eval% nxt 24000 17 s262
set_option maxHeartbeats 0 in
def sc263 : PLift (ck 24000 s262 s263 = true) := ⟨by decide +kernel⟩
def s264 : ES := eval% nxt 24000 8 s263
set_option maxHeartbeats 0 in
def sc264 : PLift (ck 24000 s263 s264 = true) := ⟨by decide +kernel⟩
def s265 : ES := eval% nxt 24000 20 s264
set_option maxHeartbeats 0 in
def sc265 : PLift (ck 24000 s264 s265 = true) := ⟨by decide +kernel⟩
def s266 : ES := eval% nxt 24000 1 s265
set_option maxHeartbeats 0 in
def sc266 : PLift (ck 24000 s265 s266 = true) := ⟨by decide +kernel⟩
def s267 : ES := eval% nxt 24000 14 s266
set_option maxHeartbeats 0 in
def sc267 : PLift (ck 24000 s266 s267 = true) := ⟨by decide +kernel⟩
def s268 : ES := eval% nxt 24000 26 s267
set_option maxHeartbeats 0 in
def sc268 : PLift (ck 24000 s267 s268 = true) := ⟨by decide +kernel⟩
def s269 : ES := ((3, 3292092484086038473, 0), [15, 0], [2, 11232526734353806640454496, 2253566690249972439892913, 13116115320468723332354832, 563391672562493109973233, 3612174418785349840517153, 127769932599656423953072, 283488, 6816, 4800, 24608, 49184, 67264, 239168, 576928, 198592, 993568, 1987139])
set_option maxHeartbeats 0 in
def sc269 : PLift (ck 23827 s268 s269 = true) := ⟨by decide +kernel⟩

theorem srun1 (hT : Code tb T1) (h : AtE tb ω c s0) : AtE tb ω c s40 := by
  replace h := ck_ok hT sc1.down h
  replace h := ck_ok hT sc2.down h
  replace h := ck_ok hT sc3.down h
  replace h := ck_ok hT sc4.down h
  replace h := ck_ok hT sc5.down h
  replace h := ck_ok hT sc6.down h
  replace h := ck_ok hT sc7.down h
  replace h := ck_ok hT sc8.down h
  replace h := ck_ok hT sc9.down h
  replace h := ck_ok hT sc10.down h
  replace h := ck_ok hT sc11.down h
  replace h := ck_ok hT sc12.down h
  replace h := ck_ok hT sc13.down h
  replace h := ck_ok hT sc14.down h
  replace h := ck_ok hT sc15.down h
  replace h := ck_ok hT sc16.down h
  replace h := ck_ok hT sc17.down h
  replace h := ck_ok hT sc18.down h
  replace h := ck_ok hT sc19.down h
  replace h := ck_ok hT sc20.down h
  replace h := ck_ok hT sc21.down h
  replace h := ck_ok hT sc22.down h
  replace h := ck_ok hT sc23.down h
  replace h := ck_ok hT sc24.down h
  replace h := ck_ok hT sc25.down h
  replace h := ck_ok hT sc26.down h
  replace h := ck_ok hT sc27.down h
  replace h := ck_ok hT sc28.down h
  replace h := ck_ok hT sc29.down h
  replace h := ck_ok hT sc30.down h
  replace h := ck_ok hT sc31.down h
  replace h := ck_ok hT sc32.down h
  replace h := ck_ok hT sc33.down h
  replace h := ck_ok hT sc34.down h
  replace h := ck_ok hT sc35.down h
  replace h := ck_ok hT sc36.down h
  replace h := ck_ok hT sc37.down h
  replace h := ck_ok hT sc38.down h
  replace h := ck_ok hT sc39.down h
  replace h := ck_ok hT sc40.down h
  exact h

theorem srun2 (hT : Code tb T1) (h : AtE tb ω c s40) : AtE tb ω c s80 := by
  replace h := ck_ok hT sc41.down h
  replace h := ck_ok hT sc42.down h
  replace h := ck_ok hT sc43.down h
  replace h := ck_ok hT sc44.down h
  replace h := ck_ok hT sc45.down h
  replace h := ck_ok hT sc46.down h
  replace h := ck_ok hT sc47.down h
  replace h := ck_ok hT sc48.down h
  replace h := ck_ok hT sc49.down h
  replace h := ck_ok hT sc50.down h
  replace h := ck_ok hT sc51.down h
  replace h := ck_ok hT sc52.down h
  replace h := ck_ok hT sc53.down h
  replace h := ck_ok hT sc54.down h
  replace h := ck_ok hT sc55.down h
  replace h := ck_ok hT sc56.down h
  replace h := ck_ok hT sc57.down h
  replace h := ck_ok hT sc58.down h
  replace h := ck_ok hT sc59.down h
  replace h := ck_ok hT sc60.down h
  replace h := ck_ok hT sc61.down h
  replace h := ck_ok hT sc62.down h
  replace h := ck_ok hT sc63.down h
  replace h := ck_ok hT sc64.down h
  replace h := ck_ok hT sc65.down h
  replace h := ck_ok hT sc66.down h
  replace h := ck_ok hT sc67.down h
  replace h := ck_ok hT sc68.down h
  replace h := ck_ok hT sc69.down h
  replace h := ck_ok hT sc70.down h
  replace h := ck_ok hT sc71.down h
  replace h := ck_ok hT sc72.down h
  replace h := ck_ok hT sc73.down h
  replace h := ck_ok hT sc74.down h
  replace h := ck_ok hT sc75.down h
  replace h := ck_ok hT sc76.down h
  replace h := ck_ok hT sc77.down h
  replace h := ck_ok hT sc78.down h
  replace h := ck_ok hT sc79.down h
  replace h := ck_ok hT sc80.down h
  exact h

theorem srun3 (hT : Code tb T1) (h : AtE tb ω c s80) : AtE tb ω c s120 := by
  replace h := ck_ok hT sc81.down h
  replace h := ck_ok hT sc82.down h
  replace h := ck_ok hT sc83.down h
  replace h := ck_ok hT sc84.down h
  replace h := ck_ok hT sc85.down h
  replace h := ck_ok hT sc86.down h
  replace h := ck_ok hT sc87.down h
  replace h := ck_ok hT sc88.down h
  replace h := ck_ok hT sc89.down h
  replace h := ck_ok hT sc90.down h
  replace h := ck_ok hT sc91.down h
  replace h := ck_ok hT sc92.down h
  replace h := ck_ok hT sc93.down h
  replace h := ck_ok hT sc94.down h
  replace h := ck_ok hT sc95.down h
  replace h := ck_ok hT sc96.down h
  replace h := ck_ok hT sc97.down h
  replace h := ck_ok hT sc98.down h
  replace h := ck_ok hT sc99.down h
  replace h := ck_ok hT sc100.down h
  replace h := ck_ok hT sc101.down h
  replace h := ck_ok hT sc102.down h
  replace h := ck_ok hT sc103.down h
  replace h := ck_ok hT sc104.down h
  replace h := ck_ok hT sc105.down h
  replace h := ck_ok hT sc106.down h
  replace h := ck_ok hT sc107.down h
  replace h := ck_ok hT sc108.down h
  replace h := ck_ok hT sc109.down h
  replace h := ck_ok hT sc110.down h
  replace h := ck_ok hT sc111.down h
  replace h := ck_ok hT sc112.down h
  replace h := ck_ok hT sc113.down h
  replace h := ck_ok hT sc114.down h
  replace h := ck_ok hT sc115.down h
  replace h := ck_ok hT sc116.down h
  replace h := ck_ok hT sc117.down h
  replace h := ck_ok hT sc118.down h
  replace h := ck_ok hT sc119.down h
  replace h := ck_ok hT sc120.down h
  exact h

theorem srun4 (hT : Code tb T1) (h : AtE tb ω c s120) : AtE tb ω c s160 := by
  replace h := ck_ok hT sc121.down h
  replace h := ck_ok hT sc122.down h
  replace h := ck_ok hT sc123.down h
  replace h := ck_ok hT sc124.down h
  replace h := ck_ok hT sc125.down h
  replace h := ck_ok hT sc126.down h
  replace h := ck_ok hT sc127.down h
  replace h := ck_ok hT sc128.down h
  replace h := ck_ok hT sc129.down h
  replace h := ck_ok hT sc130.down h
  replace h := ck_ok hT sc131.down h
  replace h := ck_ok hT sc132.down h
  replace h := ck_ok hT sc133.down h
  replace h := ck_ok hT sc134.down h
  replace h := ck_ok hT sc135.down h
  replace h := ck_ok hT sc136.down h
  replace h := ck_ok hT sc137.down h
  replace h := ck_ok hT sc138.down h
  replace h := ck_ok hT sc139.down h
  replace h := ck_ok hT sc140.down h
  replace h := ck_ok hT sc141.down h
  replace h := ck_ok hT sc142.down h
  replace h := ck_ok hT sc143.down h
  replace h := ck_ok hT sc144.down h
  replace h := ck_ok hT sc145.down h
  replace h := ck_ok hT sc146.down h
  replace h := ck_ok hT sc147.down h
  replace h := ck_ok hT sc148.down h
  replace h := ck_ok hT sc149.down h
  replace h := ck_ok hT sc150.down h
  replace h := ck_ok hT sc151.down h
  replace h := ck_ok hT sc152.down h
  replace h := ck_ok hT sc153.down h
  replace h := ck_ok hT sc154.down h
  replace h := ck_ok hT sc155.down h
  replace h := ck_ok hT sc156.down h
  replace h := ck_ok hT sc157.down h
  replace h := ck_ok hT sc158.down h
  replace h := ck_ok hT sc159.down h
  replace h := ck_ok hT sc160.down h
  exact h

theorem srun5 (hT : Code tb T1) (h : AtE tb ω c s160) : AtE tb ω c s200 := by
  replace h := ck_ok hT sc161.down h
  replace h := ck_ok hT sc162.down h
  replace h := ck_ok hT sc163.down h
  replace h := ck_ok hT sc164.down h
  replace h := ck_ok hT sc165.down h
  replace h := ck_ok hT sc166.down h
  replace h := ck_ok hT sc167.down h
  replace h := ck_ok hT sc168.down h
  replace h := ck_ok hT sc169.down h
  replace h := ck_ok hT sc170.down h
  replace h := ck_ok hT sc171.down h
  replace h := ck_ok hT sc172.down h
  replace h := ck_ok hT sc173.down h
  replace h := ck_ok hT sc174.down h
  replace h := ck_ok hT sc175.down h
  replace h := ck_ok hT sc176.down h
  replace h := ck_ok hT sc177.down h
  replace h := ck_ok hT sc178.down h
  replace h := ck_ok hT sc179.down h
  replace h := ck_ok hT sc180.down h
  replace h := ck_ok hT sc181.down h
  replace h := ck_ok hT sc182.down h
  replace h := ck_ok hT sc183.down h
  replace h := ck_ok hT sc184.down h
  replace h := ck_ok hT sc185.down h
  replace h := ck_ok hT sc186.down h
  replace h := ck_ok hT sc187.down h
  replace h := ck_ok hT sc188.down h
  replace h := ck_ok hT sc189.down h
  replace h := ck_ok hT sc190.down h
  replace h := ck_ok hT sc191.down h
  replace h := ck_ok hT sc192.down h
  replace h := ck_ok hT sc193.down h
  replace h := ck_ok hT sc194.down h
  replace h := ck_ok hT sc195.down h
  replace h := ck_ok hT sc196.down h
  replace h := ck_ok hT sc197.down h
  replace h := ck_ok hT sc198.down h
  replace h := ck_ok hT sc199.down h
  replace h := ck_ok hT sc200.down h
  exact h

theorem srun6 (hT : Code tb T1) (h : AtE tb ω c s200) : AtE tb ω c s240 := by
  replace h := ck_ok hT sc201.down h
  replace h := ck_ok hT sc202.down h
  replace h := ck_ok hT sc203.down h
  replace h := ck_ok hT sc204.down h
  replace h := ck_ok hT sc205.down h
  replace h := ck_ok hT sc206.down h
  replace h := ck_ok hT sc207.down h
  replace h := ck_ok hT sc208.down h
  replace h := ck_ok hT sc209.down h
  replace h := ck_ok hT sc210.down h
  replace h := ck_ok hT sc211.down h
  replace h := ck_ok hT sc212.down h
  replace h := ck_ok hT sc213.down h
  replace h := ck_ok hT sc214.down h
  replace h := ck_ok hT sc215.down h
  replace h := ck_ok hT sc216.down h
  replace h := ck_ok hT sc217.down h
  replace h := ck_ok hT sc218.down h
  replace h := ck_ok hT sc219.down h
  replace h := ck_ok hT sc220.down h
  replace h := ck_ok hT sc221.down h
  replace h := ck_ok hT sc222.down h
  replace h := ck_ok hT sc223.down h
  replace h := ck_ok hT sc224.down h
  replace h := ck_ok hT sc225.down h
  replace h := ck_ok hT sc226.down h
  replace h := ck_ok hT sc227.down h
  replace h := ck_ok hT sc228.down h
  replace h := ck_ok hT sc229.down h
  replace h := ck_ok hT sc230.down h
  replace h := ck_ok hT sc231.down h
  replace h := ck_ok hT sc232.down h
  replace h := ck_ok hT sc233.down h
  replace h := ck_ok hT sc234.down h
  replace h := ck_ok hT sc235.down h
  replace h := ck_ok hT sc236.down h
  replace h := ck_ok hT sc237.down h
  replace h := ck_ok hT sc238.down h
  replace h := ck_ok hT sc239.down h
  replace h := ck_ok hT sc240.down h
  exact h

theorem srun7 (hT : Code tb T1) (h : AtE tb ω c s240) : AtE tb ω c s269 := by
  replace h := ck_ok hT sc241.down h
  replace h := ck_ok hT sc242.down h
  replace h := ck_ok hT sc243.down h
  replace h := ck_ok hT sc244.down h
  replace h := ck_ok hT sc245.down h
  replace h := ck_ok hT sc246.down h
  replace h := ck_ok hT sc247.down h
  replace h := ck_ok hT sc248.down h
  replace h := ck_ok hT sc249.down h
  replace h := ck_ok hT sc250.down h
  replace h := ck_ok hT sc251.down h
  replace h := ck_ok hT sc252.down h
  replace h := ck_ok hT sc253.down h
  replace h := ck_ok hT sc254.down h
  replace h := ck_ok hT sc255.down h
  replace h := ck_ok hT sc256.down h
  replace h := ck_ok hT sc257.down h
  replace h := ck_ok hT sc258.down h
  replace h := ck_ok hT sc259.down h
  replace h := ck_ok hT sc260.down h
  replace h := ck_ok hT sc261.down h
  replace h := ck_ok hT sc262.down h
  replace h := ck_ok hT sc263.down h
  replace h := ck_ok hT sc264.down h
  replace h := ck_ok hT sc265.down h
  replace h := ck_ok hT sc266.down h
  replace h := ck_ok hT sc267.down h
  replace h := ck_ok hT sc268.down h
  replace h := ck_ok hT sc269.down h
  exact h

theorem srun (hT : Code tb T1) (h : AtE tb ω c s0) : AtE tb ω c s269 :=
  srun7 hT <| srun6 hT <| srun5 hT <| srun4 hT <| srun3 hT <| srun2 hT <| srun1 hT h

def t0 : ES := ((3, 124195, 0), [15, 0], [2, 11232526734353806640454496, 2253566690249972439892913, 13116115320468723332354832, 563391672562493109973233, 3612174418785349840517153, 127769932599656423953072, 283488, 6816, 4800, 24608, 49184, 67264, 239168, 576928, 198592, 993568])
def t1 : ES := eval% nxt 24000 32 t0
set_option maxHeartbeats 0 in
def tc1 : PLift (ck 24000 t0 t1 = true) := ⟨by decide +kernel⟩
def t2 : ES := eval% nxt 24000 62 t1
set_option maxHeartbeats 0 in
def tc2 : PLift (ck 24000 t1 t2 = true) := ⟨by decide +kernel⟩
def t3 : ES := eval% nxt 24000 26 t2
set_option maxHeartbeats 0 in
def tc3 : PLift (ck 24000 t2 t3 = true) := ⟨by decide +kernel⟩
def t4 : ES := eval% nxt 24000 7 t3
set_option maxHeartbeats 0 in
def tc4 : PLift (ck 24000 t3 t4 = true) := ⟨by decide +kernel⟩
def t5 : ES := eval% nxt 24000 85 t4
set_option maxHeartbeats 0 in
def tc5 : PLift (ck 24000 t4 t5 = true) := ⟨by decide +kernel⟩
def t6 : ES := eval% nxt 24000 12 t5
set_option maxHeartbeats 0 in
def tc6 : PLift (ck 24000 t5 t6 = true) := ⟨by decide +kernel⟩
def t7 : ES := eval% nxt 24000 14 t6
set_option maxHeartbeats 0 in
def tc7 : PLift (ck 24000 t6 t7 = true) := ⟨by decide +kernel⟩
def t8 : ES := eval% nxt 24000 24 t7
set_option maxHeartbeats 0 in
def tc8 : PLift (ck 24000 t7 t8 = true) := ⟨by decide +kernel⟩
def t9 : ES := eval% nxt 24000 20 t8
set_option maxHeartbeats 0 in
def tc9 : PLift (ck 24000 t8 t9 = true) := ⟨by decide +kernel⟩
def t10 : ES := eval% nxt 24000 32 t9
set_option maxHeartbeats 0 in
def tc10 : PLift (ck 24000 t9 t10 = true) := ⟨by decide +kernel⟩
def t11 : ES := eval% nxt 24000 21 t10
set_option maxHeartbeats 0 in
def tc11 : PLift (ck 24000 t10 t11 = true) := ⟨by decide +kernel⟩
def t12 : ES := eval% nxt 24000 19 t11
set_option maxHeartbeats 0 in
def tc12 : PLift (ck 24000 t11 t12 = true) := ⟨by decide +kernel⟩
def t13 : ES := eval% nxt 24000 159 t12
set_option maxHeartbeats 0 in
def tc13 : PLift (ck 24000 t12 t13 = true) := ⟨by decide +kernel⟩
def t14 : ES := eval% nxt 24000 21 t13
set_option maxHeartbeats 0 in
def tc14 : PLift (ck 24000 t13 t14 = true) := ⟨by decide +kernel⟩
def t15 : ES := eval% nxt 24000 14 t14
set_option maxHeartbeats 0 in
def tc15 : PLift (ck 24000 t14 t15 = true) := ⟨by decide +kernel⟩
def t16 : ES := eval% nxt 24000 6 t15
set_option maxHeartbeats 0 in
def tc16 : PLift (ck 24000 t15 t16 = true) := ⟨by decide +kernel⟩
def t17 : ES := eval% nxt 24000 48 t16
set_option maxHeartbeats 0 in
def tc17 : PLift (ck 24000 t16 t17 = true) := ⟨by decide +kernel⟩
def t18 : ES := eval% nxt 24000 13 t17
set_option maxHeartbeats 0 in
def tc18 : PLift (ck 24000 t17 t18 = true) := ⟨by decide +kernel⟩
def t19 : ES := eval% nxt 24000 26 t18
set_option maxHeartbeats 0 in
def tc19 : PLift (ck 24000 t18 t19 = true) := ⟨by decide +kernel⟩
def t20 : ES := eval% nxt 24000 19 t19
set_option maxHeartbeats 0 in
def tc20 : PLift (ck 24000 t19 t20 = true) := ⟨by decide +kernel⟩
def t21 : ES := eval% nxt 24000 23 t20
set_option maxHeartbeats 0 in
def tc21 : PLift (ck 24000 t20 t21 = true) := ⟨by decide +kernel⟩
def t22 : ES := eval% nxt 24000 24 t21
set_option maxHeartbeats 0 in
def tc22 : PLift (ck 24000 t21 t22 = true) := ⟨by decide +kernel⟩
def t23 : ES := eval% nxt 24000 25 t22
set_option maxHeartbeats 0 in
def tc23 : PLift (ck 24000 t22 t23 = true) := ⟨by decide +kernel⟩
def t24 : ES := eval% nxt 24000 14 t23
set_option maxHeartbeats 0 in
def tc24 : PLift (ck 24000 t23 t24 = true) := ⟨by decide +kernel⟩
def t25 : ES := eval% nxt 24000 32 t24
set_option maxHeartbeats 0 in
def tc25 : PLift (ck 24000 t24 t25 = true) := ⟨by decide +kernel⟩
def t26 : ES := ((1, 0, 7639), [15, 165505], [2, 61585, 17, 113408, 0, 34865, 209200, 100401, 176432, 116785, 168240, 120881, 166192, 121905, 165680, 122161, 165552])
set_option maxHeartbeats 0 in
def tc26 : PLift (ck 17347 t25 t26 = true) := ⟨by decide +kernel⟩

theorem trun1 (hT : Code tb T1) (h : AtE tb ω c t0) : AtE tb ω c t26 := by
  replace h := ck_ok hT tc1.down h
  replace h := ck_ok hT tc2.down h
  replace h := ck_ok hT tc3.down h
  replace h := ck_ok hT tc4.down h
  replace h := ck_ok hT tc5.down h
  replace h := ck_ok hT tc6.down h
  replace h := ck_ok hT tc7.down h
  replace h := ck_ok hT tc8.down h
  replace h := ck_ok hT tc9.down h
  replace h := ck_ok hT tc10.down h
  replace h := ck_ok hT tc11.down h
  replace h := ck_ok hT tc12.down h
  replace h := ck_ok hT tc13.down h
  replace h := ck_ok hT tc14.down h
  replace h := ck_ok hT tc15.down h
  replace h := ck_ok hT tc16.down h
  replace h := ck_ok hT tc17.down h
  replace h := ck_ok hT tc18.down h
  replace h := ck_ok hT tc19.down h
  replace h := ck_ok hT tc20.down h
  replace h := ck_ok hT tc21.down h
  replace h := ck_ok hT tc22.down h
  replace h := ck_ok hT tc23.down h
  replace h := ck_ok hT tc24.down h
  replace h := ck_ok hT tc25.down h
  replace h := ck_ok hT tc26.down h
  exact h

theorem trun (hT : Code tb T1) (h : AtE tb ω c t0) : AtE tb ω c t26 :=
  trun1 hT h

end Run

end BB5.Sk1

open BeaverBound Turing Turing.BusyBeaver BB5.Late BB5.Sk1 in
theorem OMA.solution : OMA.R_Constant14_c14_lower_bound_improved_R2_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro P hP T hT n u w hw hn
  obtain rfl : T = TT := funext hT
  have hc := code_tbl hP
  have h0 : AtE (tbl P) w start0 s0 := at_cfg u (by decide +kernel) (A := [(7, 1), (3, 299), (1, 0), (4, 1537), (1, 0), (4, 3073), (1, 0), (4, 4107), (1, 0), (4, 11905), (1, 0), (4, 19835), (1, 0), (4, 42443), (1, 0), (4, 48421), (1, 0), (4, 2795), (1, 0), (4, 14017), (1, 0), (4, 28035), (1, 0)])
    (B := [(2, 424), (3, 3), (2, 130955107687834575), (3, 13), (2, 9), (3, 53), (2, 197693308440496081), (3, 213), (2, 141325785003105899), (3, 853), (2, 147949462413733927), (3, 3413), (2, 5528058626031423), (3, 13653), (2, 91858040873238409), (3, 54613), (2, 411511560510645583), (3, 218453), (2, 5673346767643314484128), (3, 873811)] ++
      w.map (Prod.mk 2) ++ [(2, 124196), (2, 62098), (2, 12412), (2, 36058), (2, 14948), (2, 4204), (2, 3074), (2, 1538), (2, 300), (2, 426), (2, 17718), (2, 30679007858051784433354), (3, 10328999954217102945889), (2, 73167558514715122058483), (3, 41315999816868411783555), (2, 1182851400658467335252764), (3, 116692452779391938560541), (0, 0)])
    (by decide +kernel) rfl ⟨n, fun _ M hM => same_run hM n hn⟩
  have h1 : AtE (tbl P) w start0 t0 := sweepW hc hw (j := 124195) (srun hc h0)
  exact regCert_of_tab (matches_tbl P) (skelet1_cert hc (r := 10344) (trun hc h1))
