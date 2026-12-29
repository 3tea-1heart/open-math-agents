import OMAStatements.S_bb6_strange_ternary
import Mathlib

-- Credit: @bigdegenenergy
-- Compiles each full left-to-left Turing sweep into one step on canonical run-compressed lists.
-- Codes in List Nat: 0 is s0, 1 is s1, and n + 2 is n + 1 copies of s0 s0 s0 s1.
-- H1 is full simulation soundness of the one-sweep map (proved in R1.H1).
-- H2 is clearly easier than the raw machine: all six head states, head motion, unary 0001 runs,
-- and unbounded ternary carry chains collapse into a single list-to-list counter sweep from [0, 0, 1].
namespace OMA.R_bb6_strange_ternary_R1

open OMA.S_bb6_strange_ternary

def H1 : Prop :=
 let p (xs : List ℕ) := if xs.isEmpty then (false,([] : List ℕ)) else
  let a := xs.headD 0; let r := xs.tail
  if a=0 then (false,r) else if a=1 then (true,r) else (false,0::0::1::if a=2 then r else (a-1)::r)
 let u (m : ℕ) (a : List ℕ) := if 2 ≤ a.headD 0 then (a.headD 0+m+1)::a.tail else (m+2)::a
 let g (x : ℕ) (a : List ℕ) :=
  if x=0 then (if a.isEmpty then [] else if a.take 3=[0,0,1] then u 0 (a.drop 3) else 0::a)
  else if x=1 then 1::a else u (x-2) a
 let f (x : ℕ) (rk : List ℕ × (ℕ × List ℕ → Option (List ℕ × List ℕ))) :=
  (x::rk.1,fun ml => let m := ml.1; let l := ml.2; let r := rk.1; let k := rk.2
   if x=0 then (if m=0 then k (1,l) else if m=1 then k (2,l) else if m=2 then k (3,l) else if m=3 then some (l,0::1::r) else some (l,1::r))
   else if x=1 then (if m=0 then k (0,1::l) else if m=1 then k (4,l) else if m=2 then some (l,0::r) else if m=3 then k (0,2::l) else none)
   else if m=0 then k (0,x::l) else let t := if x=2 then r else (x-1)::r
   if m=1 then some (l,0::1::1::t) else if m=2 then some (l,0::1::0::1::t) else if m=3 then some (l,0::1::0::0::1::t) else some (l,1::0::0::1::t))
 let w (cr : Bool × List ℕ) (x : ℕ) := if 2 ≤ x then (cr.1,x::cr.2) else if cr.1 then (false,0::0::cr.2) else (true,cr.2)
 let s (xs : List ℕ) :=
  let a := p xs; let b := p a.2; let c := p b.2
  if a.1 || b.1 then none else if !c.1 then some ((0::0::1::0::1::c.2).foldr g []) else
  ((c.2.foldr f ([],fun ml => some (ml.2,if ml.1=4 then [1] else [0,1]))).2 (0,[])).map fun q =>
   let z := q.1.foldl w (true,q.2); (if z.1 then 0::0::1::2::z.2 else 0::2::z.2).foldr g []
 let v (c : Cfg) := (c.q,c.h,fun (i : ℕ) => c.l[i]?.getD .s0,fun (i : ℕ) => c.r[i]?.getD .s0)
 let e (xs : List ℕ) :=
  let b := xs.flatMap fun x => if x=0 then [Symbol.s0] else if x=1 then [.s1] else (List.replicate (x-1) [.s0,.s0,.s0,.s1]).flatten
  v ⟨.C,[],b.headD .s0,b.tail⟩
 ∀ x y c, s x = some y → v c = e x → ∃ k > 0, ∃ d, (fun o : Option Cfg => o.bind step)^[k] (some c) = some d ∧ v d = e y

-- Nonhalting reduces to totality of the run-compressed one-sweep ternary counter map from [0, 0, 1].
def H2 : Prop :=
 let p (xs : List ℕ) := if xs.isEmpty then (false,([] : List ℕ)) else
  let a := xs.headD 0; let r := xs.tail
  if a=0 then (false,r) else if a=1 then (true,r) else (false,0::0::1::if a=2 then r else (a-1)::r)
 let u (m : ℕ) (a : List ℕ) := if 2 ≤ a.headD 0 then (a.headD 0+m+1)::a.tail else (m+2)::a
 let g (x : ℕ) (a : List ℕ) :=
  if x=0 then (if a.isEmpty then [] else if a.take 3=[0,0,1] then u 0 (a.drop 3) else 0::a)
  else if x=1 then 1::a else u (x-2) a
 let f (x : ℕ) (rk : List ℕ × (ℕ × List ℕ → Option (List ℕ × List ℕ))) :=
  (x::rk.1,fun ml => let m := ml.1; let l := ml.2; let r := rk.1; let k := rk.2
   if x=0 then (if m=0 then k (1,l) else if m=1 then k (2,l) else if m=2 then k (3,l) else if m=3 then some (l,0::1::r) else some (l,1::r))
   else if x=1 then (if m=0 then k (0,1::l) else if m=1 then k (4,l) else if m=2 then some (l,0::r) else if m=3 then k (0,2::l) else none)
   else if m=0 then k (0,x::l) else let t := if x=2 then r else (x-1)::r
   if m=1 then some (l,0::1::1::t) else if m=2 then some (l,0::1::0::1::t) else if m=3 then some (l,0::1::0::0::1::t) else some (l,1::0::0::1::t))
 let w (cr : Bool × List ℕ) (x : ℕ) := if 2 ≤ x then (cr.1,x::cr.2) else if cr.1 then (false,0::0::cr.2) else (true,cr.2)
 let s (xs : List ℕ) :=
  let a := p xs; let b := p a.2; let c := p b.2
  if a.1 || b.1 then none else if !c.1 then some ((0::0::1::0::1::c.2).foldr g []) else
  ((c.2.foldr f ([],fun ml => some (ml.2,if ml.1=4 then [1] else [0,1]))).2 (0,[])).map fun q =>
   let z := q.1.foldl w (true,q.2); (if z.1 then 0::0::1::2::z.2 else 0::2::z.2).foldr g []
 ∀ n, (fun x => x.bind s)^[n] (some [0,0,1]) ≠ none

theorem liftRun {β : Type}
    (f : List ℕ → Option (List ℕ))
    (v : Cfg → β) (e : List ℕ → β)
    (h : ∀ p q c, f p = some q → v c = e p →
      ∃ k > 0, ∃ d, (fun x : Option Cfg => x.bind step)^[k] (some c) = some d ∧ v d = e q)
    (total : ∀ n, (fun x => x.bind f)^[n] (some [0,0,1]) ≠ none)
    (start : v ⟨.C,[],.s0,[.s0,.s1]⟩ = e [0,0,1]) :
    ∀ n, run n ≠ none := by
  have hr : ∀ n, run n = (fun x : Option Cfg => x.bind step)^[n] (some ⟨.A,[],.s0,[]⟩) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [run, ih, Function.iterate_succ_apply']
  have h3 : run 3 = some ⟨.C,[],.s0,[.s0,.s1]⟩ := rfl
  have progress : ∀ n, ∃ k ≥ n + 3, ∃ p c,
      (fun x => x.bind f)^[n] (some [0,0,1]) = some p ∧ run k = some c ∧ v c = e p := by
    intro n
    induction n with
    | zero => exact ⟨3, Nat.le_refl _, [0,0,1], ⟨.C,[],.s0,[.s0,.s1]⟩, rfl, h3, start⟩
    | succ n ih =>
      obtain ⟨k, hk, p, c, hp, hc, he⟩ := ih
      have ok := total (n + 1)
      rw [Function.iterate_succ_apply', hp] at ok
      change f p ≠ none at ok
      cases hq : f p with
      | none => exact (ok hq).elim
      | some q =>
        obtain ⟨d, hd, b, hb, hview⟩ := h p q c hq he
        refine ⟨d + k, by omega, q, b, ?_, ?_, hview⟩
        · rwa [Function.iterate_succ_apply', hp]
        · rwa [hr, Function.iterate_add_apply, ← hr, hc]
  intro n dead
  obtain ⟨k, hk, p, c, _, hc, _⟩ := progress n
  have haltThen (d : ℕ) : (fun x : Option Cfg => x.bind step)^[d] none = none := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [show k = (k - n) + n by omega, hr, Function.iterate_add_apply, ← hr, dead, haltThen] at hc
  contradiction

theorem main : H1 → H2 → type_of% @OMA.S_bb6_strange_ternary.main := by
  intro h t
  exact liftRun _ _ _ h t rfl

end OMA.R_bb6_strange_ternary_R1
