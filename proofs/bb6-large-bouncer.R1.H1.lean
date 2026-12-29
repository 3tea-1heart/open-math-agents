import OMAReductions.R_bb6_large_bouncer_R1
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.P_bb6_large_bouncer_R1_H1

open S_bb6_large_bouncer
variable {α β : Type}

abbrev Block := Fin 5

abbrev Mode := Fin 3

abbrev Position := Mode × List Block × List Bool

def Position.mode (p : Position) : Mode := p.1

def Position.left (p : Position) : List Block := p.2.1

def Position.right (p : Position) : List Bool := p.2.2

def Block.bits (b : Block) : List Bool :=
  List.replicate (1+b.val/3) false ++ List.replicate (1+b.val%3) true

def rightKind (r : List Bool) : Nat :=
  if r.headD false then 3
  else if !(r[1]?.getD false) then 0
  else if !(r[2]?.getD false) then 1
  else if !(r[3]?.getD false) then 2
  else 3

def localStep (m : Mode) (l : List Block) (r : List Bool) : Option Position :=
  let z := [false,true]
  let b (j : Nat) := r[j]?.getD false
  let a : List (Fin 5) → Option (List (Fin 5)) := fun
    | [] => some ([0] : List (Fin 5))
    | 0::s => some (1::s)
    | 1::s => some (2::s)
    | 2::_ => none
    | 3::s => some (0::0::s)
    | _::s => some (0::1::s)
  match m,l with
  | 2,1::s => some (2,s,[false,false,false]++r)
  | 2,2::s => (a s).map (fun t => (0,t,[false,false,false]++r))
  | 2,[0] => some (0,[0],z++r)
  | 2,0::0::s => some (2,s,z++z++r)
  | 2,0::1::s => (a s).map (fun t => (0,t,z++z++r))
  | 2,0::2::s => some (2,s,z++z++z++r)
  | 2,0::3::s => some (0,1::s,z++r)
  | 2,0::4::s => some (0,2::s,z++r)
  | _,_ =>
    let s := if m=2 && !l.isEmpty then (if l.headD 3=3 then 0 else 1)::l.tail else l
    if b 0 then none
    else if !b 1 then
      if m=2 then some (0,(if l.isEmpty then 0 else if l.headD 3=3 then 1 else 2)::l.tail,z++r.drop 2)
      else some (2,l,z++r.drop 2)
    else if !b 2 then some (1,(if m=2 then 1 else 0)::s,r.drop 2)
    else if !b 3 then some (0,(if m=2 then 4 else 3)::s,r.drop 3)
    else none

def stackStep (p : Position) : Option Position :=
  (localStep p.mode (p.left.take 3) (p.right.take 4)).map fun o =>
    ⟨o.mode, o.left ++ p.left.drop 3, o.right ++ p.right.drop 4⟩

def iterate (f : α → Option α) (s : Option α) : ℕ → Option α
  | 0 => s
  | n+1 => (iterate f s n).bind f

theorem iterate_add (f : α → Option α) (s : Option α) (n k : ℕ) :
    iterate f s (n+k) = iterate f (iterate f s n) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (iterate f s (n+k)).bind f = (iterate f (iterate f s n) k).bind f
    rw [ih]

theorem iterate_none (f : α → Option α) (n : ℕ) : iterate f none n = none := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate, ih]

abbrev Stream := ℕ → Bool

def prepend (b : Bool) (s : Stream) : Stream
  | 0 => b
  | n+1 => s n

def dropFirst (s : Stream) : Stream := fun n => s (n+1)

def extend (bits : List Bool) (s : Stream) : Stream :=
  bits.foldr prepend s

def blank : Stream := fun _ => false

structure Split (α : Type) where
  q : State
  atRight : Bool
  left : α
  right : α

def move (pop : α → Option (Bool × α)) (push : Bool → α → α)
    (c : Split α) : Option (Split α) := do
  if c.atRight then
    let (h, tail) ← pop c.right
    let (b, direction, q) ← table c.q h
    if direction then
      return ⟨q, true, push b c.left, tail⟩
    else
      return ⟨q, false, c.left, push b tail⟩
  else
    let (h, tail) ← pop c.left
    let (b, direction, q) ← table c.q h
    if direction then
      return ⟨q, true, push b tail, c.right⟩
    else
      return ⟨q, false, tail, push b c.right⟩

def streamMove : Split Stream → Option (Split Stream) :=
  move (fun s => some (s 0, dropFirst s)) prepend

structure Tape where
  q : State
  left : Stream
  current : Bool
  right : Stream

def tapeStep (c : Tape) : Option Tape := do
  let (b, direction, q) ← table c.q c.current
  if direction then
    return ⟨q, prepend b c.left, c.right 0, dropFirst c.right⟩
  else
    return ⟨q, dropFirst c.left, c.left 0, prepend b c.right⟩

def unsplit (c : Split Stream) : Tape :=
  if c.atRight then ⟨c.q, c.left, c.right 0, dropFirst c.right⟩
  else ⟨c.q, dropFirst c.left, c.left 0, c.right⟩

theorem unsplit_step (p : Split Stream) :
    (streamMove p).map unsplit = tapeStep (unsplit p) := by
  rcases p with ⟨q, side, l, r⟩
  cases side
  · cases h : table q (l 0) with
    | none => simp [streamMove, move, unsplit, tapeStep, h]
    | some s =>
      rcases s with ⟨b, direction, q'⟩
      cases direction <;> simp [streamMove, move, unsplit, tapeStep, h, dropFirst]
  · cases h : table q (r 0) with
    | none => simp [streamMove, move, unsplit, tapeStep, h]
    | some s =>
      rcases s with ⟨b, direction, q'⟩
      cases direction <;> simp [streamMove, move, unsplit, tapeStep, h, dropFirst]

def fromCfg (c : Cfg) : Tape :=
  ⟨c.q, extend c.l blank, c.h, extend c.r blank⟩

theorem fromCfg_step (c : Cfg) : (step c).map fromCfg = tapeStep (fromCfg c) := by
  rcases c with ⟨q, l, h, r⟩
  cases q <;> cases h <;> cases l <;> cases r <;> rfl

def Mode.state (m : Mode) : State := if m=2 then .D else if m=1 then .F else .A

def Mode.atRight (m : Mode) : Bool := !(m==2)

def stackBits (l : List Block) : List Bool := l.flatMap Block.bits

def splitPosition (p : Position) : Split Stream :=
  ⟨p.mode.state, p.mode.atRight, extend (stackBits p.left) blank, extend p.right blank⟩

def LocalSimulation : Prop :=
  ∀ p p', stackStep p = some p' →
    ∃ k > 0, iterate tapeStep (some (unsplit (splitPosition p))) k =
      some (unsplit (splitPosition p'))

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

deriving instance DecidableEq for State
deriving instance DecidableEq for Split

structure Segment where
  cells : List Bool
  openEnd : Bool
  deriving DecidableEq

def Segment.push (b : Bool) (s : Segment) : Segment :=
  match b, s with
  | false, ⟨[], false⟩ => s
  | _, _ => ⟨b :: s.cells, s.openEnd⟩

def Segment.pop : Segment → Option (Bool × Segment)
  | ⟨b :: cells, o⟩ => some (b, ⟨cells, o⟩)
  | ⟨[], false⟩ => some (false, ⟨[], false⟩)
  | ⟨[], true⟩ => none

def Segment.eval (s : Segment) (tail : Stream) : Stream :=
  extend s.cells (if s.openEnd then tail else blank)

def build (cells : List Bool) (openEnd : Bool) : Segment :=
  cells.foldr Segment.push ⟨[], openEnd⟩

theorem eval_push (b : Bool) (s : Segment) (tail : Stream) :
    (s.push b).eval tail = prepend b (s.eval tail) := by
  rcases s with ⟨cells, o⟩
  cases cells <;> cases o <;> cases b <;> try rfl
  funext n
  cases n <;> rfl

theorem eval_pop {s t : Segment} {b : Bool} (tail : Stream)
    (h : s.pop = some (b,t)) :
    s.eval tail 0 = b ∧ dropFirst (s.eval tail) = t.eval tail := by
  rcases s with ⟨cells, o⟩
  cases cells with
  | nil =>
    cases o <;> simp [Segment.pop] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩
  | cons c cs =>
    simp [Segment.pop] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem eval_build (cells : List Bool) (o : Bool) (t : Stream) :
    (build cells o).eval t = extend cells (if o then t else blank) := by
  induction cells with
  | nil => rfl
  | cons b bs ih =>
    change (Segment.push b (build bs o)).eval t = prepend b (extend bs _)
    rw [eval_push, ih]

def symbolStep : Split Segment → Option (Split Segment) :=
  move Segment.pop Segment.push

def decode (l r : Stream) (p : Split Segment) : Split Stream :=
  ⟨p.q, p.atRight, p.left.eval l, p.right.eval r⟩

theorem symbol_refines (l r : Stream) {p p' : Split Segment}
    (h : symbolStep p = some p') :
    streamMove (decode l r p) = some (decode l r p') := by
  rcases p with ⟨q, side, ls, rs⟩
  cases side
  · cases hs : ls.pop with
    | none => simp [symbolStep, move, hs] at h
    | some p =>
      rcases p with ⟨b,t⟩
      obtain ⟨hb, ht⟩ := eval_pop l hs
      cases hq : table q b with
      | none => simp [symbolStep, move, hs, hq] at h
      | some s =>
        rcases s with ⟨w, d, q'⟩
        cases d <;> simp [symbolStep, move, hs, hq] at h <;> subst p' <;>
          simp [streamMove, move, decode, hb, ht, hq, eval_push]
  · cases hs : rs.pop with
    | none => simp [symbolStep, move, hs] at h
    | some p =>
      rcases p with ⟨b,t⟩
      obtain ⟨hb, ht⟩ := eval_pop r hs
      cases hq : table q b with
      | none => simp [symbolStep, move, hs, hq] at h
      | some s =>
        rcases s with ⟨w, d, q'⟩
        cases d <;> simp [symbolStep, move, hs, hq] at h <;> subst p' <;>
          simp [streamMove, move, decode, hb, ht, hq, eval_push]

theorem symbol_iterates (l r : Stream) (p : Split Segment) (n : ℕ)
    {t : Split Segment} (h : iterate symbolStep (some p) n = some t) :
    iterate streamMove (some (decode l r p)) n = some (decode l r t) := by
  induction n generalizing t with
  | zero => simp [iterate] at h; subst t; rfl
  | succ n ih =>
    rw [iterate] at h ⊢
    cases hs : iterate symbolStep (some p) n with
    | none => simp [hs] at h
    | some mid =>
      rw [ih hs]
      rw [hs] at h
      exact symbol_refines l r h

def localSplit (lo ro : Bool) (p : Position) : Split Segment :=
  ⟨p.mode.state, p.mode.atRight,
    build (stackBits p.left ++ if lo then [false] else []) lo,
    build p.right ro⟩

def duration (m : Mode) (l : List Block) (r : List Bool) : Nat :=
  match m, l with
  | 2, 1 :: _ => 3
  | 2, 2 :: _ => 6
  | 2, 0 :: [] => 9
  | 2, 0 :: 0 :: _ => 8
  | 2, 0 :: 1 :: _ => 11
  | 2, 0 :: 2 :: _ => 10
  | 2, 0 :: 3 :: _ => 9
  | 2, 0 :: 4 :: _ => 9
  | 2, _ => if rightKind r = 1 then 5 else if rightKind r = 2 then 6 else 9
  | _, _ => if rightKind r = 1 then 2 else 3

def localCheck (m : Mode) (l : List Block) (r : List Bool) : Bool :=
  let leftOpen := l.length == 3
  let rightOpen := r.length == 4
  match localStep m l r with
  | none => true
  | some p =>
    decide (iterate symbolStep (some (localSplit leftOpen rightOpen ⟨m,l,r⟩)) (duration m l r) =
      some (localSplit leftOpen rightOpen p))

def shortLists (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | n+1 => [] :: alphabet.flatMap fun x => (shortLists alphabet n).map (x :: ·)

theorem mem_shortLists (alphabet : List α) (all : ∀ x, x ∈ alphabet)
    (n : ℕ) (l : List α) (h : l.length ≤ n) : l ∈ shortLists alphabet n := by
  induction n generalizing l with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by omega)
    simp [e, shortLists]
  | succ n ih =>
    cases l with
    | nil => simp [shortLists]
    | cons x xs =>
      have hs : xs.length ≤ n := by simpa using h
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
        ⟨x, all x, List.mem_map.mpr ⟨xs, ih xs hs, rfl⟩⟩)

def blocks : List Block := [0, 1, 2, 3, 4]

def bits : List Bool := [false,true]

def checkOne (m : Mode) (l : List Block) : Bool :=
  (shortLists bits 4).all (localCheck m l)

def checkBatch (m : Mode) (b : Block) : Bool :=
  (shortLists blocks 2).all fun l => checkOne m (b :: l)

set_option maxRecDepth 4096 in

theorem check_nil (m : Mode) : checkOne m [] = true := by
  fin_cases m <;> decide +kernel

set_option maxRecDepth 4096 in
theorem check_batch (m : Mode) (b : Block) : checkBatch m b = true := by
  fin_cases m <;> fin_cases b <;> decide +kernel

theorem every_local_check (m : Mode) (l : List Block) (r : List Bool)
    (hl : l.length ≤ 3) (hr : r.length ≤ 4) : localCheck m l r = true := by
  have mr := mem_shortLists bits (by intro x; cases x <;> simp [bits]) 4 r hr
  cases l with
  | nil => exact List.all_eq_true.mp (check_nil m) r mr
  | cons b ls =>
    have hs : ls.length ≤ 2 := by simp at hl; omega
    have ml := mem_shortLists blocks
      (by intro x; fin_cases x <;> decide) 2 ls hs
    exact List.all_eq_true.mp (List.all_eq_true.mp (check_batch m b) ls ml) r mr

theorem find_local {m : Mode} {l : List Block} {r : List Bool} {p : Position}
    (ok : localCheck m l r = true) (h : localStep m l r = some p) :
    ∃ k > 0,
      iterate symbolStep (some (localSplit (l.length == 3) (r.length == 4) ⟨m,l,r⟩)) k =
        some (localSplit (l.length == 3) (r.length == 4) p) := by
  refine ⟨duration m l r, ?_, ?_⟩
  · unfold duration
    split <;> try decide
    all_goals split <;> try decide
    all_goals split <;> decide
  · simp only [localCheck, h] at ok
    exact of_decide_eq_true ok

theorem extend_append (x y : List Bool) (t : Stream) :
    extend (x ++ y) t = extend x (extend y t) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    change prepend b (extend (bs ++ y) t) = prepend b (extend bs (extend y t))
    rw [ih]

theorem prepend_dropFirst (s : Stream) : prepend (s 0) (dropFirst s) = s := by
  funext n
  cases n <;> rfl

theorem stack_starts_zero (l : List Block) : extend (stackBits l) blank 0 = false := by
  cases l with
  | nil => rfl
  | cons x xs => fin_cases x <;> rfl

theorem decode_left (l t : List Block) (o : Bool) (h : o = false → t = []) :
    (build (stackBits l ++ if o then [false] else []) o).eval
      (dropFirst (extend (stackBits t) blank)) = extend (stackBits (l ++ t)) blank := by
  rw [eval_build, extend_append]
  simp only [stackBits, List.flatMap_append, extend_append]
  congr 1
  cases o with
  | false => rw [h rfl]; rfl
  | true =>
    change prepend false (dropFirst (extend (stackBits t) blank)) = _
    rw [← stack_starts_zero t, prepend_dropFirst]
    rfl

theorem decode_right (r t : List Bool) (o : Bool) (h : o = false → t = []) :
    (build r o).eval (extend t blank) = extend (r ++ t) blank := by
  rw [eval_build, extend_append]
  cases o with
  | false => rw [h rfl]; rfl
  | true => rfl

theorem decode_append (p : Position) (l : List Block) (r : List Bool)
    (lo ro : Bool) (hl : lo = false → l = []) (hr : ro = false → r = []) :
    decode (dropFirst (extend (stackBits l) blank)) (extend r blank) (localSplit lo ro p) =
      splitPosition ⟨p.mode, p.left ++ l, p.right ++ r⟩ := by
  simp only [decode, localSplit, splitPosition, decode_left _ _ _ hl, decode_right _ _ _ hr, Position.mode, Position.left, Position.right]

theorem empty_tail {α : Type} (l : List α) (n : ℕ) :
    ((l.take n).length == n) = false → l.drop n = [] := by
  intro h
  apply List.length_eq_zero_iff.mp
  simp only [List.length_drop, List.length_take] at *
  have hn : min n l.length ≠ n := by
    intro he
    simp [he] at h
  omega

theorem stack_simulation : LocalSimulation := by
  intro p p' h
  let n := 3
  let l := p.left.take n
  let w := 4
  let r := p.right.take w
  change (localStep p.mode l r).map _ = some p' at h
  cases e : localStep p.mode l r with
  | none => simp [e] at h
  | some u =>
    simp only [e, Option.map_some, Option.some.injEq] at h
    subst p'
    have hck := every_local_check p.mode l r (by simp [l,n]) (by simp [r,w])
    obtain ⟨k, hk, hrun⟩ := find_local hck e
    have hl := empty_tail p.left n
    have hr := empty_tail p.right w
    have moved := symbol_iterates
      (dropFirst (extend (stackBits (p.left.drop n)) blank))
      (extend (p.right.drop w) blank) _ k hrun
    rw [decode_append _ _ _ _ _ hl hr, decode_append _ _ _ _ _ hl hr] at moved
    change iterate streamMove
      (some (splitPosition (p.mode,l ++ p.left.drop n,r ++ p.right.drop w))) k = _ at moved
    have ep : (p.mode,l ++ p.left.drop n,r ++ p.right.drop w) = p := by
      rcases p with ⟨m,x,y⟩
      simp [l,r,Position.mode,Position.left,Position.right]
    rw [ep] at moved
    have eTape := iterate_map unsplit unsplit_step (some (splitPosition p)) k
    rw [moved] at eTape
    exact ⟨k, hk, eTape.symm⟩

def view (c : Cfg) : State × Bool × Stream × Stream :=
  (c.q,c.h,fun (i : Nat) => c.l[i]?.getD false,fun (i : Nat) => c.r[i]?.getD false)

def encodeCfg (p : Position) : Cfg :=
  let (m,l,r) := p
  let a := l.flatMap Block.bits
  ⟨if m=2 then .D else if m=1 then .F else .A,if m=2 then a.tail else a,
    if m=2 then a.headD false else r.headD false,if m=2 then r else r.tail⟩

def tapeView (p : Tape) : State × Bool × Stream × Stream :=
  (p.q,p.current,p.left,p.right)

theorem tapeView_injective : Function.Injective tapeView := by
  rintro ⟨q,l,h,r⟩ ⟨q',l',h',r'⟩ e
  simp [tapeView] at e
  rcases e with ⟨rfl,rfl,rfl,rfl⟩
  rfl

theorem extend_get (l : List Bool) (i : Nat) :
    extend l blank i = l[i]?.getD false := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem view_eq (c : Cfg) : view c = tapeView (fromCfg c) := by
  have ext (xs : List Bool) :
      (fun i : Nat => xs[i]?.getD false) = extend xs blank :=
    funext (fun i => (extend_get xs i).symm)
  simp only [view, tapeView, fromCfg, ext]

theorem encode_eq (p : Position) : fromCfg (encodeCfg p) = unsplit (splitPosition p) := by
  rcases p with ⟨m,l,r⟩
  have head (xs : List Bool) : xs.head?.getD false = extend xs blank 0 := by
    cases xs <;> rfl
  have tail (xs : List Bool) : extend xs.tail blank = dropFirst (extend xs blank) := by
    cases xs <;> rfl
  fin_cases m <;>
    simp [encodeCfg, unsplit, splitPosition, Mode.atRight, Mode.state, fromCfg, stackBits,
      Position.mode, Position.left, Position.right, head, tail]

theorem function_iterate (f : α → Option α) (s : Option α) (n : Nat) :
    (fun x : Option α => x.bind f)^[n] s = iterate f s n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]; rfl

theorem sound :
    ∀ p q c, stackStep p = some q → view c = view (encodeCfg p) →
      ∃ k > 0, ∃ d, (fun x : Option Cfg => x.bind step)^[k] (some c) = some d ∧
        view d = view (encodeCfg q) := by
  intro p q c h hv
  obtain ⟨k,hk,hstep⟩ := stack_simulation p q h
  have eq₁ : fromCfg c = unsplit (splitPosition p) := by
    rw [view_eq, view_eq] at hv
    rw [← encode_eq]
    exact tapeView_injective hv
  have hm := iterate_map fromCfg fromCfg_step (some c) k
  change (iterate step (some c) k).map fromCfg = iterate tapeStep (some (fromCfg c)) k at hm
  rw [eq₁,hstep,← encode_eq] at hm
  cases hd : iterate step (some c) k with
  | none => simp [hd] at hm
  | some d =>
    refine ⟨k,hk,d,?_,?_⟩
    · rwa [function_iterate]
    · rw [view_eq, view_eq]
      rw [hd] at hm
      exact congrArg tapeView (Option.some.inj hm)

end OMA.P_bb6_large_bouncer_R1_H1

theorem OMA.solution : OMA.R_bb6_large_bouncer_R1.H1 :=
  OMA.P_bb6_large_bouncer_R1_H1.sound
