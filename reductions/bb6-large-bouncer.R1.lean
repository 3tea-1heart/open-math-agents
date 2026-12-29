import OMAStatements.S_bb6_large_bouncer
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_bb6_large_bouncer_R1

open OMA.S_bb6_large_bouncer

/- The five symbols encode 01, 011, 0111, 001, and 0011. -/
def H1 : Prop :=
  let g : Fin 3 × List (Fin 5) × List Bool → Option (Fin 3 × List (Fin 5) × List Bool) :=
    fun (m,l,r) =>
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
  let f := fun (m,l,r) =>
    (g (m,l.take 3,r.take 4)).map fun (m',l',r') => (m',l'++l.drop 3,r'++r.drop 4)
  let v := fun c : Cfg => (c.q,c.h,fun (i : Nat) => c.l[i]?.getD false,fun (i : Nat) => c.r[i]?.getD false)
  let e := fun (p : Fin 3 × List (Fin 5) × List Bool) =>
    let (m,l,r) := p
    let a := l.flatMap fun b => List.replicate (1+b.val/3) false ++ List.replicate (1+b.val%3) true
    v ⟨if m=2 then .D else if m=1 then .F else .A,if m=2 then a.tail else a,
      if m=2 then a.headD false else r.headD false,if m=2 then r else r.tail⟩
  ∀ p q c, f p = some q → v c = e p →
    ∃ k > 0, ∃ d, (fun x : Option Cfg => x.bind step)^[k] (some c) = some d ∧ v d = e q

-- Safety now concerns finite prefix edits in three cursor modes.
def H2 : Prop :=
  let g : Fin 3 × List (Fin 5) × List Bool → Option (Fin 3 × List (Fin 5) × List Bool) :=
    fun (m,l,r) =>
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
  let f := fun (m,l,r) =>
    (g (m,l.take 3,r.take 4)).map fun (m',l',r') => (m',l'++l.drop 3,r'++r.drop 4)
  ∀ n, (fun x => x.bind f)^[n] (some (0,[],[])) ≠ none

theorem liftRun {β : Type}
    (f : Fin 3 × List (Fin 5) × List Bool → Option (Fin 3 × List (Fin 5) × List Bool))
    (v : Cfg → β) (e : Fin 3 × List (Fin 5) × List Bool → β)
    (h : ∀ p q c, f p = some q → v c = e p →
      ∃ k > 0, ∃ d, (fun x : Option Cfg => x.bind step)^[k] (some c) = some d ∧ v d = e q)
    (total : ∀ n, (fun x => x.bind f)^[n] (some (0,[],[])) ≠ none)
    (start : v ⟨.A, [], false, []⟩ = e (0,[],[])) :
    ∀ n, run n ≠ none := by
  have hr : ∀ n, run n = (fun x : Option Cfg => x.bind step)^[n] (some ⟨.A, [], false, []⟩) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [run, ih, Function.iterate_succ_apply']
  have progress : ∀ n, ∃ k ≥ n, ∃ p c,
      (fun x => x.bind f)^[n] (some (0,[],[])) = some p ∧ run k = some c ∧ v c = e p := by
    intro n
    induction n with
    | zero => exact ⟨0, Nat.le_refl _, _, _, rfl, rfl, start⟩
    | succ n ih =>
      obtain ⟨k, hk, p, c, hp, hc, he⟩ := ih
      have ok := total (n+1)
      rw [Function.iterate_succ_apply', hp] at ok
      change f p ≠ none at ok
      cases hq : f p with
      | none => exact (ok hq).elim
      | some q =>
        obtain ⟨d, hd, b, hb, hview⟩ := h p q c hq he
        refine ⟨d+k, by omega, q, b, ?_, ?_, hview⟩
        · rwa [Function.iterate_succ_apply', hp]
        · rwa [hr, Function.iterate_add_apply, ← hr, hc]
  intro n dead
  obtain ⟨k, hk, p, c, _, hc, _⟩ := progress n
  have haltThen (d : ℕ) : (fun x : Option Cfg => x.bind step)^[d] none = none := by
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply', ih]; rfl
  rw [show k = (k-n)+n by omega, hr, Function.iterate_add_apply, ← hr, dead, haltThen] at hc
  contradiction

theorem main : H1 → H2 → type_of% @OMA.S_bb6_large_bouncer.main := by
  intro h t
  exact liftRun _ _ _ h t rfl

end OMA.R_bb6_large_bouncer_R1
