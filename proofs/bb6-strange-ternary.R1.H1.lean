import OMAReductions.R_bb6_strange_ternary_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_bb6_strange_ternary_R1_H1

open OMA.S_bb6_strange_ternary

variable {α β : Type}

def iterate (f : α → Option α) (s : Option α) : ℕ → Option α
  | 0 => s
  | n + 1 => (iterate f s n).bind f

theorem iterate_add (f : α → Option α) (s : Option α) (n k : ℕ) :
    iterate f s (n + k) = iterate f (iterate f s n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (iterate f s (n + k)).bind f = (iterate f (iterate f s n) k).bind f
    rw [ih]

theorem iterate_map {f : α → Option α} {g : β → Option β} (e : α → β)
    (h : ∀ c, (f c).map e = g (e c)) (s : Option α) (n : ℕ) :
    (iterate f s n).map e = iterate g (s.map e) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate, ← ih]
    cases iterate f s n with
    | none => rfl
    | some c => exact h c

theorem function_iterate (f : α → Option α) (s : Option α) (n : ℕ) :
    (fun x : Option α => x.bind f)^[n] s = iterate f s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

abbrev Stream := ℕ → Symbol

def blank : Stream := fun _ => .s0

def prepend (b : Symbol) (s : Stream) : Stream
  | 0 => b
  | n + 1 => s n

def dropFirst (s : Stream) : Stream := fun n => s (n + 1)

def extend (bits : List Symbol) (s : Stream) : Stream :=
  bits.foldr prepend s

theorem prepend_zero_blank : prepend .s0 blank = blank := by
  funext i
  cases i <;> rfl

theorem extend_append (a b : List Symbol) (s : Stream) :
    extend (a ++ b) s = extend a (extend b s) :=
  List.foldr_append

structure Tape where
  q : State
  left : Stream
  current : Symbol
  right : Stream

def tapeStep (c : Tape) : Option Tape := do
  let (b, direction, q) ← table c.q c.current
  if direction then
    return ⟨q, prepend b c.left, c.right 0, dropFirst c.right⟩
  else
    return ⟨q, dropFirst c.left, c.left 0, prepend b c.right⟩

def mkTape (q : State) (l r : Stream) : Tape :=
  ⟨q, l, r 0, dropFirst r⟩

def fromCfg (c : Cfg) : Tape :=
  ⟨c.q, extend c.l blank, c.h, extend c.r blank⟩

theorem fromCfg_step (c : Cfg) : (step c).map fromCfg = tapeStep (fromCfg c) := by
  rcases c with ⟨q, l, h, r⟩
  cases q <;> cases h <;> cases l <;> cases r <;> rfl

def pop := fun xs : List ℕ =>
  if xs.isEmpty then (false,([] : List ℕ))
  else let a := xs.headD 0; let r := xs.tail
    if a=0 then (false,r) else if a=1 then (true,r) else (false,0::0::1::if a=2 then r else (a-1)::r)

def pushRun := fun (m : ℕ) (a : List ℕ) =>
  if 2 ≤ a.headD 0 then (a.headD 0+m+1)::a.tail else (m+2)::a

def stepNorm := fun (x : ℕ) (a : List ℕ) =>
  if x=0 then (if a.isEmpty then [] else if a.take 3=[0,0,1] then pushRun 0 (a.drop 3) else 0::a)
  else if x=1 then 1::a else pushRun (x-2) a

def stepFwd := fun (x : ℕ) (rk : List ℕ × (ℕ × List ℕ → Option (List ℕ × List ℕ))) =>
  (x::rk.1,fun (ml : ℕ × List ℕ) => let m := ml.1; let l := ml.2; let r := rk.1; let k := rk.2
    if x=0 then (if m=0 then k (1,l) else if m=1 then k (2,l) else if m=2 then k (3,l) else if m=3 then some (l,0::1::r) else some (l,1::r))
    else if x=1 then (if m=0 then k (0,1::l) else if m=1 then k (4,l) else if m=2 then some (l,0::r) else if m=3 then k (0,2::l) else none)
    else if m=0 then k (0,x::l) else let t := if x=2 then r else (x-1)::r
      if m=1 then some (l,0::1::1::t) else if m=2 then some (l,0::1::0::1::t) else if m=3 then some (l,0::1::0::0::1::t) else some (l,1::0::0::1::t))

def baseFwd : List ℕ × (ℕ × List ℕ → Option (List ℕ × List ℕ)) :=
  ([],fun ml => some (ml.2,if ml.1=4 then [1] else [0,1]))

def stepUnwind := fun (cr : Bool × List ℕ) (x : ℕ) =>
  if 2 ≤ x then (cr.1,x::cr.2) else if cr.1 then (false,0::0::cr.2) else (true,cr.2)

def sweep := fun xs : List ℕ =>
  let p0 := pop xs; let p1 := pop p0.2; let p2 := pop p1.2
  if p0.1 || p1.1 then none else if !p2.1 then some ((0::0::1::0::1::p2.2).foldr stepNorm []) else
    ((p2.2.foldr stepFwd baseFwd).2 (0,[])).map
      fun lq => let zt := lq.1.foldl stepUnwind (true,lq.2)
        (if zt.1 then 0::0::1::2::zt.2 else 0::2::zt.2).foldr stepNorm []

def rBlock : List Symbol := [.s0, .s0, .s0, .s1]
def rBlocks (n : ℕ) : List Symbol := (List.replicate n rBlock).flatten

def lBlock : List Symbol := [.s0, .s1, .s1, .s1]
def lBlocks (n : ℕ) : List Symbol := (List.replicate n lBlock).flatten

theorem rBlocks_succ (n : ℕ) : rBlocks (n + 1) = rBlock ++ rBlocks n := by
  simp only [rBlocks, List.replicate_succ, List.flatten_cons]

theorem rBlocks_add (a b : ℕ) : rBlocks (a + b) = rBlocks a ++ rBlocks b := by
  simp only [rBlocks, List.replicate_add, List.flatten_append]

theorem rBlocks_snoc (n : ℕ) : rBlocks (n + 1) = rBlocks n ++ rBlock := by
  rw [rBlocks_add]
  rfl

theorem lBlocks_succ (n : ℕ) : lBlocks (n + 1) = lBlock ++ lBlocks n := by
  simp only [lBlocks, List.replicate_succ, List.flatten_cons]

theorem lBlocks_snoc (n : ℕ) : lBlocks (n + 1) = lBlocks n ++ lBlock := by
  simp only [lBlocks, List.replicate_add, List.flatten_append]
  rfl

def atomBits := fun x : ℕ =>
  if x=0 then [Symbol.s0] else if x=1 then [.s1] else (List.replicate (x-1) [.s0,.s0,.s0,.s1]).flatten

theorem atomBits_zero : atomBits 0 = [.s0] := rfl
theorem atomBits_one : atomBits 1 = [.s1] := rfl
theorem atomBits_run (n : ℕ) : atomBits (n + 2) = rBlocks (n + 1) := rfl

def decode (xs : List Nat) : List Symbol :=
  xs.flatMap atomBits

def atomStream (xs : List Nat) : Stream :=
  extend (decode xs) blank

theorem atomStream_nil : atomStream [] = blank := rfl

theorem atomStream_cons (a : Nat) (xs : List Nat) :
    atomStream (a :: xs) = extend (atomBits a) (atomStream xs) := by
  simp [atomStream, decode, extend_append]

theorem pop_spec (xs : List Nat) :
    atomStream xs = prepend (if (pop xs).1 then .s1 else .s0) (atomStream (pop xs).2) := by
  cases xs with
  | nil => exact prepend_zero_blank.symm
  | cons a r =>
    rcases a with _ | _ | n
    · rfl
    · rfl
    · cases n with
      | zero => rfl
      | succ m =>
        have hpop : pop ((m + 3) :: r) = (false, 0 :: 0 :: 1 :: (m + 2) :: r) := rfl
        rw [hpop]
        simp only [Bool.false_eq_true, ↓reduceIte, atomStream_cons, atomBits_zero, atomBits_one,
          atomBits_run, rBlocks_succ]
        rfl

theorem pushRun_spec (m : Nat) (acc : List Nat) :
    atomStream (pushRun m acc) = extend (rBlocks (m + 1)) (atomStream acc) := by
  cases acc with
  | nil => simp [pushRun, atomStream_cons, atomBits_run]
  | cons x rest =>
    rcases x with _ | _ | k
    · simp [pushRun, atomStream_cons, atomBits_run]
    · simp [pushRun, atomStream_cons, atomBits_run]
    · have hle : 2 ≤ k + 2 := by omega
      have hpr : pushRun m ((k + 2) :: rest) = (k + 2 + m + 1) :: rest := by
        simp [pushRun, hle]
      rw [hpr]
      have h1 : k + 2 + m + 1 = (k + m + 1) + 2 := by omega
      rw [h1, atomStream_cons, atomBits_run, atomStream_cons, atomBits_run]
      rw [show k + m + 1 + 1 = (m + 1) + (k + 1) by omega, rBlocks_add, extend_append]

theorem stepNorm_spec (a : Nat) (acc : List Nat) :
    atomStream (stepNorm a acc) = extend (atomBits a) (atomStream acc) := by
  rcases a with _ | _ | m
  · by_cases h0 : acc.isEmpty
    · have hnil : acc = [] := List.isEmpty_iff.mp h0
      subst hnil
      simp [stepNorm, atomBits_zero, atomStream_nil, extend, prepend_zero_blank]
    · by_cases h1 : acc.take 3 = [0, 0, 1]
      · have hsn : stepNorm 0 acc = pushRun 0 (acc.drop 3) := by simp [stepNorm, h0, h1]
        rw [hsn, pushRun_spec]
        have hsplit : acc = [0, 0, 1] ++ acc.drop 3 := by
          rw [← h1, List.take_append_drop]
        conv_rhs => rw [hsplit]
        rfl
      · have hsn : stepNorm 0 acc = 0 :: acc := by simp [stepNorm, h0, h1]
        rw [hsn, atomStream_cons]
  · rfl
  · change atomStream (pushRun m acc) = extend (rBlocks (m + 1)) (atomStream acc)
    exact pushRun_spec m acc

theorem norm_spec (xs : List Nat) :
    atomStream (xs.foldr stepNorm []) = atomStream xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.foldr_cons, stepNorm_spec, ih, atomStream_cons]

theorem d_run (n : ℕ) (l r : Stream) :
    iterate tapeStep (some (mkTape .D l (extend (rBlocks n) r))) (4 * n) =
      some (mkTape .D (extend (lBlocks n) l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [show 4 * (n + 1) = 4 + 4 * n by omega, iterate_add, rBlocks_succ, extend_append]
    have h4 : iterate tapeStep (some (mkTape .D l (extend rBlock (extend (rBlocks n) r)))) 4 =
        some (mkTape .D (extend lBlock l) (extend (rBlocks n) r)) := rfl
    rw [h4, ih, lBlocks_snoc, extend_append]

theorem c_run_false (n : ℕ) (l r : Stream) :
    iterate tapeStep (some (mkTape .C (extend (lBlocks n) l) (prepend .s1 r))) (6 * n) =
      some (mkTape .C l (prepend .s1 (extend (rBlocks n) r))) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [show 6 * (n + 1) = 6 + 6 * n by omega, iterate_add, lBlocks_succ, extend_append]
    have h6 : iterate tapeStep
        (some (mkTape .C (extend lBlock (extend (lBlocks n) l)) (prepend .s1 r))) 6 =
        some (mkTape .C (extend (lBlocks n) l) (prepend .s1 (extend rBlock r))) := rfl
    rw [h6, ih, rBlocks_snoc, extend_append]

theorem c_run_true (n : ℕ) (l r : Stream) :
    iterate tapeStep (some (mkTape .C (prepend .s1 (extend (lBlocks n) l)) (prepend .s1 r))) (8 * n) =
      some (mkTape .C (prepend .s1 l) (prepend .s1 (extend (rBlocks n) r))) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, iterate_add, lBlocks_succ, extend_append]
    have h8 : iterate tapeStep
        (some (mkTape .C (prepend .s1 (extend lBlock (extend (lBlocks n) l))) (prepend .s1 r))) 8 =
        some (mkTape .C (prepend .s1 (extend (lBlocks n) l)) (prepend .s1 (extend rBlock r))) := rfl
    rw [h8, ih, rBlocks_snoc, extend_append]

def stackAtom : Nat → List Symbol
  | n + 2 => lBlocks (n + 1)
  | _ => [.s1]

def stackStream (l : List Nat) : Stream :=
  extend (l.flatMap stackAtom) (extend [.s0, .s1, .s1] blank)

theorem stackStream_cons (x : Nat) (l : List Nat) :
    stackStream (x :: l) = extend (stackAtom x) (stackStream l) := by
  simp [stackStream, extend_append]

def fwdPrefix : Nat → List Symbol
  | 0 => []
  | 1 => [.s1]
  | 2 => [.s1, .s1]
  | 3 => [.s1, .s1, .s1]
  | _ => [.s1, .s1]

def fwdState : Nat → State
  | 0 => .D
  | 1 => .E
  | 2 => .A
  | 3 => .B
  | _ => .F

def fwdTape (m : Nat) (l r : List Nat) : Tape :=
  mkTape (fwdState m) (extend (fwdPrefix m) (stackStream l)) (atomStream r)

def turnTape (l rt : List Nat) : Tape :=
  mkTape .C (prepend .s1 (stackStream l)) (prepend .s1 (atomStream rt))

theorem foldr_stepFwd_fst (xs : List Nat) : (xs.foldr stepFwd baseFwd).1 = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [stepFwd, ih]

theorem forward_spec (xs : List Nat) :
    ∀ m ≤ 4, ∀ l lt rt, (xs.foldr stepFwd baseFwd).2 (m, l) = some (lt, rt) →
      ∃ k > 0, iterate tapeStep (some (fwdTape m l xs)) k = some (turnTape lt rt) := by
  induction xs with
  | nil =>
    intro m hm l lt rt h
    simp only [List.foldr_nil, baseFwd, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    interval_cases m
    · exact ⟨5, by omega, rfl⟩
    · exact ⟨4, by omega, rfl⟩
    · exact ⟨3, by omega, rfl⟩
    · exact ⟨2, by omega, rfl⟩
    · exact ⟨1, by omega, rfl⟩
  | cons a rest ih =>
    intro m hm l lt rt h
    have hfst := foldr_stepFwd_fst rest
    rcases hfold : rest.foldr stepFwd baseFwd with ⟨r_eq, kfn⟩
    rw [hfold] at hfst
    simp only at hfst
    subst r_eq
    simp only [List.foldr_cons, hfold, stepFwd] at h
    have ih' : ∀ m' ≤ 4, ∀ l', kfn (m', l') = some (lt, rt) →
        ∃ k > 0, iterate tapeStep (some (fwdTape m' l' rest)) k = some (turnTape lt rt) := by
      intro m' hm' l' hk
      apply ih m' hm' l' lt rt
      rw [hfold]
      exact hk
    rcases a with _ | _ | n
    · interval_cases m
      · obtain ⟨k, hk, hstep⟩ := ih' 1 (by omega) l h
        have h1 : iterate tapeStep (some (fwdTape 0 l (0 :: rest))) 1 = some (fwdTape 1 l rest) := rfl
        exact ⟨1 + k, by omega, by rw [iterate_add, h1]; exact hstep⟩
      · obtain ⟨k, hk, hstep⟩ := ih' 2 (by omega) l h
        have h1 : iterate tapeStep (some (fwdTape 1 l (0 :: rest))) 1 = some (fwdTape 2 l rest) := rfl
        exact ⟨1 + k, by omega, by rw [iterate_add, h1]; exact hstep⟩
      · obtain ⟨k, hk, hstep⟩ := ih' 3 (by omega) l h
        have h1 : iterate tapeStep (some (fwdTape 2 l (0 :: rest))) 1 = some (fwdTape 3 l rest) := rfl
        exact ⟨1 + k, by omega, by rw [iterate_add, h1]; exact hstep⟩
      · simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨2, by omega, rfl⟩
      · simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨1, by omega, rfl⟩
    · interval_cases m
      · obtain ⟨k, hk, hstep⟩ := ih' 0 (by omega) (1 :: l) h
        have h1 : iterate tapeStep (some (fwdTape 0 l (1 :: rest))) 1 =
            some (fwdTape 0 (1 :: l) rest) := rfl
        exact ⟨1 + k, by omega, by rw [iterate_add, h1]; exact hstep⟩
      · obtain ⟨k, hk, hstep⟩ := ih' 4 (by omega) l h
        have h1 : iterate tapeStep (some (fwdTape 1 l (1 :: rest))) 1 = some (fwdTape 4 l rest) := rfl
        exact ⟨1 + k, by omega, by rw [iterate_add, h1]; exact hstep⟩
      · simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact ⟨1, by omega, rfl⟩
      · obtain ⟨k, hk, hstep⟩ := ih' 0 (by omega) (2 :: l) h
        have h1 : iterate tapeStep (some (fwdTape 3 l (1 :: rest))) 1 =
            some (fwdTape 0 (2 :: l) rest) := rfl
        exact ⟨1 + k, by omega, by rw [iterate_add, h1]; exact hstep⟩
      · simp at h
    · interval_cases m
      · obtain ⟨k, hk, hstep⟩ := ih' 0 (by omega) ((n + 2) :: l) h
        refine ⟨4 * (n + 1) + k, by omega, ?_⟩
        rw [iterate_add]
        have hd := d_run (n + 1) (stackStream l) (atomStream rest)
        have heq1 : fwdTape 0 l ((n + 2) :: rest) =
            mkTape .D (stackStream l) (extend (rBlocks (n + 1)) (atomStream rest)) := by
          simp [fwdTape, fwdState, fwdPrefix, atomStream_cons, atomBits_run, extend]
        have heq2 : mkTape .D (extend (lBlocks (n + 1)) (stackStream l)) (atomStream rest) =
            fwdTape 0 ((n + 2) :: l) rest := by
          simp [fwdTape, fwdState, fwdPrefix, stackStream_cons, stackAtom, extend]
        rw [heq1, hd, heq2]
        exact hstep
      · cases n with
        | zero =>
          simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨4, by omega, rfl⟩
        | succ m' =>
          simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨4, by omega, ?_⟩
          have hl : fwdTape 1 l ((m' + 1 + 2) :: rest) =
              mkTape (fwdState 1) (extend (fwdPrefix 1) (stackStream l))
                (extend rBlock (extend (rBlocks (m' + 1)) (atomStream rest))) := by
            rw [fwdTape, atomStream_cons, atomBits_run, rBlocks_succ, extend_append]
          rw [hl]
          simp only [turnTape, atomStream_cons, atomBits_zero, atomBits_one, atomBits_run]
          rfl
      · cases n with
        | zero =>
          simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨3, by omega, rfl⟩
        | succ m' =>
          simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨3, by omega, ?_⟩
          have hl : fwdTape 2 l ((m' + 1 + 2) :: rest) =
              mkTape (fwdState 2) (extend (fwdPrefix 2) (stackStream l))
                (extend rBlock (extend (rBlocks (m' + 1)) (atomStream rest))) := by
            rw [fwdTape, atomStream_cons, atomBits_run, rBlocks_succ, extend_append]
          rw [hl]
          simp only [turnTape, atomStream_cons, atomBits_zero, atomBits_one, atomBits_run]
          rfl
      · cases n with
        | zero =>
          simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨2, by omega, rfl⟩
        | succ m' =>
          simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨2, by omega, ?_⟩
          have hl : fwdTape 3 l ((m' + 1 + 2) :: rest) =
              mkTape (fwdState 3) (extend (fwdPrefix 3) (stackStream l))
                (extend rBlock (extend (rBlocks (m' + 1)) (atomStream rest))) := by
            rw [fwdTape, atomStream_cons, atomBits_run, rBlocks_succ, extend_append]
          rw [hl]
          simp only [turnTape, atomStream_cons, atomBits_zero, atomBits_one, atomBits_run]
          rfl
      · cases n with
        | zero =>
          simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact ⟨1, by omega, rfl⟩
        | succ m' =>
          simp only [↓reduceIte, Nat.reduceEqDiff, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          refine ⟨1, by omega, ?_⟩
          have hl : fwdTape 4 l ((m' + 1 + 2) :: rest) =
              mkTape (fwdState 4) (extend (fwdPrefix 4) (stackStream l))
                (extend rBlock (extend (rBlocks (m' + 1)) (atomStream rest))) := by
            rw [fwdTape, atomStream_cons, atomBits_run, rBlocks_succ, extend_append]
          rw [hl]
          simp only [turnTape, atomStream_cons, atomBits_zero, atomBits_one, atomBits_run]
          rfl

def unwTape (c : Bool) (l r : List Nat) : Tape :=
  mkTape .C (if c then prepend .s1 (stackStream l) else stackStream l) (prepend .s1 (atomStream r))

theorem unwind_spec (l : List Nat) :
    ∀ (c : Bool) (r : List Nat),
      ∃ k > 0, iterate tapeStep (some (unwTape c l r)) k =
        some (mkTape .C blank (atomStream
          (let zt := l.foldl stepUnwind (c, r)
           if zt.1 then 0 :: 0 :: 1 :: 2 :: zt.2 else 0 :: 2 :: zt.2))) := by
  induction l with
  | nil =>
    intro c r
    cases c
    · exact ⟨6, by omega, rfl⟩
    · exact ⟨12, by omega, rfl⟩
  | cons x rest ih =>
    intro c r
    rcases x with _ | _ | n
    · cases c
      · obtain ⟨k, hk, hstep⟩ := ih true r
        exact ⟨k, hk, hstep⟩
      · obtain ⟨k, hk, hstep⟩ := ih false (0 :: 0 :: r)
        have h2 : iterate tapeStep (some (unwTape true (0 :: rest) r)) 2 =
            some (unwTape false rest (0 :: 0 :: r)) := rfl
        refine ⟨2 + k, by omega, ?_⟩
        rw [iterate_add, h2]
        exact hstep
    · cases c
      · obtain ⟨k, hk, hstep⟩ := ih true r
        exact ⟨k, hk, hstep⟩
      · obtain ⟨k, hk, hstep⟩ := ih false (0 :: 0 :: r)
        have h2 : iterate tapeStep (some (unwTape true (1 :: rest) r)) 2 =
            some (unwTape false rest (0 :: 0 :: r)) := rfl
        refine ⟨2 + k, by omega, ?_⟩
        rw [iterate_add, h2]
        exact hstep
    · cases c
      · obtain ⟨k, hk, hstep⟩ := ih false ((n + 2) :: r)
        refine ⟨6 * (n + 1) + k, by omega, ?_⟩
        rw [iterate_add]
        have hc6 := c_run_false (n + 1) (stackStream rest) (atomStream r)
        have heq1 : unwTape false ((n + 2) :: rest) r =
            mkTape .C (extend (lBlocks (n + 1)) (stackStream rest)) (prepend .s1 (atomStream r)) := by
          simp [unwTape, stackStream_cons, stackAtom]
        have heq2 : mkTape .C (stackStream rest) (prepend .s1 (extend (rBlocks (n + 1)) (atomStream r))) =
            unwTape false rest ((n + 2) :: r) := by
          simp [unwTape, atomStream_cons, atomBits_run]
        rw [heq1, hc6, heq2]
        exact hstep
      · obtain ⟨k, hk, hstep⟩ := ih true ((n + 2) :: r)
        refine ⟨8 * (n + 1) + k, by omega, ?_⟩
        rw [iterate_add]
        have hc8 := c_run_true (n + 1) (stackStream rest) (atomStream r)
        have heq1 : unwTape true ((n + 2) :: rest) r =
            mkTape .C (prepend .s1 (extend (lBlocks (n + 1)) (stackStream rest)))
              (prepend .s1 (atomStream r)) := by
          simp [unwTape, stackStream_cons, stackAtom]
        have heq2 : mkTape .C (prepend .s1 (stackStream rest))
              (prepend .s1 (extend (rBlocks (n + 1)) (atomStream r))) =
            unwTape true rest ((n + 2) :: r) := by
          simp [unwTape, atomStream_cons, atomBits_run]
        rw [heq1, hc8, heq2]
        exact hstep

theorem sweep_tape_spec (p q : List Nat) (h : sweep p = some q) :
    ∃ k > 0, iterate tapeStep (some (mkTape .C blank (atomStream p))) k =
      some (mkTape .C blank (atomStream q)) := by
  unfold sweep at h
  have hp0 := pop_spec p
  rcases eb0 : pop p with ⟨b0, r1⟩
  have hp1 := pop_spec r1
  rcases eb1 : pop r1 with ⟨b1, r2⟩
  have hp2 := pop_spec r2
  rcases eb2 : pop r2 with ⟨b2, r3⟩
  rw [eb0] at hp0 h
  dsimp only at hp0 h
  rw [eb1] at hp1 h
  dsimp only at hp1 h
  rw [eb2] at hp2 h
  dsimp only at hp2 h
  cases b0
  · cases b1
    · cases b2
      · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Option.some.injEq] at h
        subst q
        rw [hp0, hp1, hp2, norm_spec]
        exact ⟨8, by omega, rfl⟩
      · simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.not_true,
          Option.map_eq_some_iff] at h
        obtain ⟨⟨lt, rt⟩, hfwd, hq⟩ := h
        subst q
        rw [hp0, hp1, hp2, norm_spec]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k1, hk1, hstep1⟩ := forward_spec r3 0 (by omega) [] lt rt hfwd
        obtain ⟨k2, hk2, hstep2⟩ := unwind_spec lt true rt
        refine ⟨3 + k1 + k2, by omega, ?_⟩
        rw [show 3 + k1 + k2 = (3 + k1) + k2 by omega, iterate_add, iterate_add]
        have h3 : iterate tapeStep
            (some (mkTape .C blank (prepend .s0 (prepend .s0 (prepend .s1 (atomStream r3)))))) 3 =
            some (fwdTape 0 [] r3) := rfl
        rw [h3, hstep1]
        exact hstep2
    · simp at h
  · simp at h

def view (c : Cfg) : State × Symbol × Stream × Stream :=
  (c.q, c.h, fun (i : Nat) => c.l[i]?.getD .s0, fun (i : Nat) => c.r[i]?.getD .s0)

def encodeCfg (xs : List Nat) : Cfg :=
  let bits := decode xs
  ⟨.C, [], bits.headD .s0, bits.tail⟩

def tapeView (t : Tape) : State × Symbol × Stream × Stream :=
  (t.q, t.current, t.left, t.right)

theorem tapeView_injective : Function.Injective tapeView := by
  rintro ⟨q, l, h, r⟩ ⟨q', l', h', r'⟩ e
  simp [tapeView] at e
  rcases e with ⟨rfl, rfl, rfl, rfl⟩
  rfl

theorem extend_get (l : List Symbol) (i : Nat) :
    extend l blank i = l[i]?.getD .s0 := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem view_eq (c : Cfg) : view c = tapeView (fromCfg c) := by
  have ext (xs : List Symbol) :
      (fun i : Nat => xs[i]?.getD .s0) = extend xs blank :=
    funext (fun i => (extend_get xs i).symm)
  simp only [view, tapeView, fromCfg, ext]

theorem encode_eq (xs : List Nat) : fromCfg (encodeCfg xs) = mkTape .C blank (atomStream xs) := by
  simp only [encodeCfg, mkTape, fromCfg, atomStream]
  cases decode xs <;> rfl

theorem sound :
    ∀ x y c, sweep x = some y → view c = view (encodeCfg x) →
      ∃ k > 0, ∃ d, (fun o : Option Cfg => o.bind step)^[k] (some c) = some d ∧
        view d = view (encodeCfg y) := by
  intro p0 q0 c hsweep hv
  obtain ⟨k, hk, hstep⟩ := sweep_tape_spec p0 q0 hsweep
  have eq1 : fromCfg c = mkTape .C blank (atomStream p0) := by
    rw [view_eq, view_eq, encode_eq] at hv
    exact tapeView_injective hv
  have hm := iterate_map fromCfg fromCfg_step (some c) k
  change (iterate step (some c) k).map fromCfg = iterate tapeStep (some (fromCfg c)) k at hm
  rw [eq1, hstep, ← encode_eq] at hm
  cases hd : iterate step (some c) k with
  | none => simp [hd] at hm
  | some d =>
    refine ⟨k, hk, d, ?_, ?_⟩
    · rwa [function_iterate]
    · rw [view_eq, view_eq]
      rw [hd] at hm
      exact congrArg tapeView (Option.some.inj hm)

end OMA.P_bb6_strange_ternary_R1_H1

theorem OMA.solution : OMA.R_bb6_strange_ternary_R1.H1 :=
  OMA.P_bb6_strange_ternary_R1_H1.sound
