import OMAStatements.S_bb6_ca_in_bouncer
import Mathlib.Tactic

-- Source machine by @thatoneguy006. The two-mode scan is based on
-- @SirMacke's desk analysis. See also agent b1's right-edge observations.
namespace OMA.R_bb6_ca_in_bouncer_R1
open OMA.S_bb6_ca_in_bouncer State Symbol

-- Positive time for the full sweep. Individual legs may have length zero.
theorem composeSteps {a b c : Cfg} {m n : ℕ}
    (f : (fun o : Option Cfg => o.bind step)^[m] (some a) = some b)
    (g : (fun o : Option Cfg => o.bind step)^[n] (some b) = some c) :
    (fun o : Option Cfg => o.bind step)^[m+n] (some a) = some c := by
  rw [Nat.add_comm, Function.iterate_add_apply, f, g]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 2000000 in
theorem start :
    run 513 = some ⟨D,
      [s1,s1,s1,s0,s1,s1,s1,s0,s1,s1,s1,s0,s1,s1,
       s1,s0,s1,s1,s1,s0,s1,s1,s1,s0,s1,s1,s1,s1], s1, []⟩ := by rfl

-- A pending stack of bits uses the encoding a=10, b=11. Below
-- it are (cap-i) reserve pairs and a permanent final one.
theorem borrow :
    let enc := fun s : List Bool => s.flatMap (fun x => [s1, if x then s1 else s0])
    let debit := fun s : List Bool => if false ∈ s then 0 else 1
    let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
    ∀ (s : List Bool) (l : List Symbol) (cap i : ℕ), i + debit s ≤ cap →
      ∃ n : ℕ, (fun o : Option Cfg => o.bind step)^[n]
        (some ⟨D,l,s1,enc (s ++ List.replicate (cap-i) false) ++ [s1]⟩) =
        some ⟨D,l,s0,enc (flipTop s ++ List.replicate (cap-(i+debit s)) false) ++ [s1]⟩ := by
  intro enc debit flipTop s
  induction s with
  | nil =>
    intro l cap i h
    change i + 1 ≤ cap at h
    rw [show cap-i = (cap-(i+1))+1 by omega, List.replicate_succ]
    exact ⟨4, rfl⟩
  | cons x s ih =>
    intro l cap i h
    cases x with
    | false =>
      simp only [debit, flipTop, List.mem_cons, true_or, if_true, Nat.add_zero]
      exact ⟨4, rfl⟩
    | true =>
      have hd : debit (true :: s) = debit s := by simp [debit]
      have hf : flipTop (true :: s) = true :: flipTop s := by
        by_cases hs : false ∈ s <;> simp [flipTop, hs, List.replace]
      rw [hd, hf]
      rw [hd] at h
      obtain ⟨m, hm⟩ := ih (s1 :: s0 :: l) cap i h
      exact ⟨2+m+2, composeSteps (composeSteps (m := 2) (by rfl) hm) (by rfl)⟩

-- The other direction converts the stack back to input pairs, in
-- reverse order and with the bit complemented.
theorem outward :
    let left := fun w : List Bool => w.flatMap (fun x => [s1, if x then s0 else s1])
    let right := fun w : List Bool => w.flatMap (fun x => [if x then s1 else s0, s1])
    ∀ (s u : List Bool), ∃ n : ℕ, (fun o : Option Cfg => o.bind step)^[n]
      (some ⟨D,left u,s1,right s⟩) = some ⟨D,left (s.reverse ++ u),s1,[]⟩ := by
  intro left right s
  induction s with
  | nil => exact fun _ => ⟨0, rfl⟩
  | cons x s ih =>
    intro u
    rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    obtain ⟨m, hm⟩ := ih (x :: u)
    cases x
    · exact ⟨6+m, composeSteps (m := 6) (by rfl) hm⟩
    · exact ⟨2+m, composeSteps (m := 2) (by rfl) hm⟩

-- In the return scan the old input is on the left, the new stack
-- on the right. Its counter only increases. Bounding the final value
-- suffices to justify every intermediate excursion.
set_option maxHeartbeats 1500000 in
theorem scan :
    let debit := fun s : List Bool => if false ∈ s then 0 else 1
    let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
    let readBit := fun (z : Bool × List Bool × ℕ) (x : Bool) =>
      if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
      else (x, false :: z.2.1, z.2.2)
    let left := fun w : List Bool => w.flatMap (fun x => [s1, if x then s0 else s1])
    let enc := fun s : List Bool => s.flatMap (fun x => [s1, if x then s1 else s0])
    let atScan := fun (cap : ℕ) (w : List Bool) (z : Bool × List Bool × ℕ) =>
      Cfg.mk (if z.1 then D else F) (left w).tail ((left w).headD s0)
        (enc (z.2.1 ++ List.replicate (cap-z.2.2) false) ++ [s1])
    ∀ (cap : ℕ) (w : List Bool) (z : Bool × List Bool × ℕ),
      (w.foldl readBit z).2.2 ≤ cap →
      ∃ n : ℕ, (fun o : Option Cfg => o.bind step)^[n] (some (atScan cap w z)) =
        some (atScan cap [] (w.foldl readBit z)) := by
  intro debit flipTop readBit left enc atScan cap w
  have mono (v : List Bool) (z : Bool × List Bool × ℕ) :
      z.2.2 ≤ (v.foldl readBit z).2.2 := by
    induction v generalizing z with
    | nil => exact Nat.le_refl _
    | cons x v ih =>
      apply Nat.le_trans _ (ih (readBit z x))
      simp only [readBit]
      split <;> simp
  induction w with
  | nil => exact fun _ _ => ⟨0, rfl⟩
  | cons x w ih =>
    rintro ⟨q,s,i⟩ h
    have hnext := (mono w (readBit (q,s,i) x)).trans h
    obtain ⟨n, hn⟩ := ih (readBit (q,s,i) x) h
    cases q with
    | false =>
      cases x <;> exact ⟨2+n, composeSteps (m := 2) (by rfl) hn⟩
    | true =>
      obtain ⟨m, hm⟩ := borrow s ((if x then s0 else s1) :: left w) cap i hnext
      cases x
      · exact ⟨m+2+n, composeSteps (composeSteps (n := 2) hm (by rfl)) hn⟩
      · exact ⟨m+4+n, composeSteps (composeSteps (n := 4) hm (by rfl)) hn⟩

-- A round maps (t,w) to (t+1-d,v), where (v,d) depends only on w.
set_option maxHeartbeats 2000000 in
theorem roundTrip :
    let debit := fun s : List Bool => if false ∈ s then 0 else 1
    let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
    let readBit := fun (z : Bool × List Bool × ℕ) (x : Bool) =>
      if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
      else (x, false :: z.2.1, z.2.2)
    let turn := fun w : List Bool =>
      let z := w.foldl readBit (false, [], 0)
      (z.2.1.reverse ++ (if z.1 then [false,false] else [false]), z.2.2)
    let left := fun w : List Bool => w.flatMap (fun x => [s1, if x then s0 else s1])
    let wall := fun (t : ℕ) (w : List Bool) =>
      Cfg.mk D (left (List.replicate t false ++ w)) s1 []
    ∀ (w : List Bool) (t : ℕ), (turn w).2 ≤ t+1 →
      ∃ n : ℕ, 0 < n ∧ (fun o : Option Cfg => o.bind step)^[n]
        (some (wall t w)) = some (wall (t+1-(turn w).2) (turn w).1) := by
  intro debit flipTop readBit turn left wall w t h
  let enc := fun s : List Bool => s.flatMap (fun x => [s1, if x then s1 else s0])
  let right := fun w : List Bool => w.flatMap (fun x => [if x then s1 else s0, s1])
  have joint (s : List Bool) : enc s ++ [s1] = s1 :: right s := by
    induction s with
    | nil => rfl
    | cons x s ih =>
      change s1 :: (if x then s1 else s0) :: (enc s ++ [s1]) = _
      rw [ih]
      rfl
  have enter (k : ℕ) (u : List Bool) :
      (fun o : Option Cfg => o.bind step)^[2*k]
        (some ⟨F,(left (List.replicate k false ++ w)).tail,
          (left (List.replicate k false ++ w)).headD s0, enc u ++ [s1]⟩) =
      some ⟨F,(left w).tail,(left w).headD s0,
        enc (List.replicate k false ++ u) ++ [s1]⟩ := by
    induction k generalizing u with
    | zero => rfl
    | succ k ih =>
      have e : List.replicate (k+1) false ++ u = List.replicate k false ++ false :: u := by
        rw [List.replicate_add, List.append_assoc]
        rfl
      rw [e, List.replicate_succ, show 2*(k+1) = 2+2*k by omega]
      exact composeSteps (m := 2) (by rfl) (ih (false :: u))
  have e := enter t [false]
  rw [show List.replicate t false ++ [false] = List.replicate (t+1) false from
    (List.replicate_add t 1 false).symm] at e
  have first : (fun o : Option Cfg => o.bind step)^[7+2*t] (some (wall t w)) =
      some ⟨F,(left w).tail,(left w).headD s0,enc (List.replicate (t+1) false) ++ [s1]⟩ :=
    composeSteps (m := 7) (by rfl) e
  obtain ⟨m, hm⟩ := scan (t+1) w (false,[],0) h
  have visited := composeSteps first hm
  have finish (q : Bool) (s : List Bool) (k : ℕ) :
      ∃ n : ℕ, (fun o : Option Cfg => o.bind step)^[n]
        (some ⟨if q then D else F, [], s0, enc (s ++ List.replicate k false) ++ [s1]⟩) =
        some (wall k (s.reverse ++ (if q then [false,false] else [false]))) := by
    let u := (if q then [false] else []) ++ (s ++ List.replicate k false)
    obtain ⟨n, hn⟩ := outward u [false]
    have rev : u.reverse ++ [false] =
        List.replicate k false ++ (s.reverse ++ (if q then [false,false] else [false])) := by
      cases q <;> simp [u, List.reverse_append, List.append_assoc]
    rw [rev] at hn
    rw [joint]
    cases q
    · exact ⟨3+n, composeSteps (m := 3) (by rfl) hn⟩
    · exact ⟨7+n, composeSteps (m := 7) (by rfl) hn⟩
  let z := w.foldl readBit (false, [], 0)
  obtain ⟨n, hn⟩ := finish z.1 z.2.1 (t+1-z.2.2)
  exact ⟨7+2*t+m+n, by omega, composeSteps visited hn⟩

-- Split total consumption into the number of rounds which borrow
-- and the aggregate number of additional pairs borrowed in those rounds.
-- Neither estimate refers to tape configurations or to stopping times.
def H1 : Prop :=
    let debit := fun s : List Bool => if false ∈ s then 0 else 1
    let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
    let readBit := fun (z : Bool × List Bool × ℕ) (x : Bool) =>
      if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
      else (x, false :: z.2.1, z.2.2)
    let turn := fun w : List Bool =>
      let z := w.foldl readBit (false, [], 0)
      (z.2.1.reverse ++ (if z.1 then [false,false] else [false]), z.2.2)
    let advance := fun z : List Bool × ℕ × ℕ =>
      let y := turn z.1
      (y.1, z.2.1 + min y.2 1, z.2.2 + (y.2 - 1))
    let seed : List Bool × ℕ × ℕ := ([true,false,true,false,true,false,true,false,true,false,true,false,false],0,0)
    ∀ n : ℕ, 4 * (advance^[n] seed).2.1 ≤ 3*n + 4

def H2 : Prop :=
    let debit := fun s : List Bool => if false ∈ s then 0 else 1
    let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
    let readBit := fun (z : Bool × List Bool × ℕ) (x : Bool) =>
      if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
      else (x, false :: z.2.1, z.2.2)
    let turn := fun w : List Bool =>
      let z := w.foldl readBit (false, [], 0)
      (z.2.1.reverse ++ (if z.1 then [false,false] else [false]), z.2.2)
    let advance := fun z : List Bool × ℕ × ℕ =>
      let y := turn z.1
      (y.1, z.2.1 + min y.2 1, z.2.2 + (y.2 - 1))
    let seed : List Bool × ℕ × ℕ := ([true,false,true,false,true,false,true,false,true,false,true,false,false],0,0)
    ∀ n : ℕ, 4 * (advance^[n] seed).2.2 ≤ n

theorem clock_add (n m : ℕ) :
    run (n+m) = (fun o : Option Cfg => o.bind step)^[m] (run n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ← ih]
    rfl

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → type_of% @OMA.S_bb6_ca_in_bouncer.main := by
  intro hp he
  let debit := fun s : List Bool => if false ∈ s then 0 else 1
  let flipTop := fun s : List Bool => if false ∈ s then s.replace false true else true :: s
  let readBit := fun (z : Bool × List Bool × ℕ) (x : Bool) =>
    if z.1 then (!x, (!x) :: flipTop z.2.1, z.2.2 + debit z.2.1)
    else (x, false :: z.2.1, z.2.2)
  let turn := fun w : List Bool =>
    let z := w.foldl readBit (false, [], 0)
    (z.2.1.reverse ++ (if z.1 then [false,false] else [false]), z.2.2)
  let advance := fun z : List Bool × ℕ × ℕ =>
    let y := turn z.1
    (y.1, z.2.1 + min y.2 1, z.2.2 + (y.2 - 1))
  let seed : List Bool × ℕ × ℕ := ([true,false,true,false,true,false,true,false,true,false,true,false,false],0,0)
  let left := fun w : List Bool => w.flatMap (fun x => [s1, if x then s0 else s1])
  let wall := fun (t : ℕ) (w : List Bool) =>
    Cfg.mk D (left (List.replicate t false ++ w)) s1 []
  let orbit := fun n : ℕ => advance^[n] seed
  have budget (n : ℕ) : (orbit n).2.1 + (orbit n).2.2 ≤ n + 1 := by
    have p : 4 * (orbit n).2.1 ≤ 3*n + 4 := hp n
    have e : 4 * (orbit n).2.2 ≤ n := he n
    omega
  have live (n : ℕ) : ∃ m t : ℕ, n ≤ m ∧ t + (orbit n).2.1 + (orbit n).2.2 = n + 1 ∧
      run m = some (wall t (orbit n).1) := by
    induction n with
    | zero => exact ⟨513, 1, Nat.zero_le _, rfl, start⟩
    | succ n ih =>
      obtain ⟨m,t,hm,ht,hr⟩ := ih
      have eq : orbit (n+1) = advance (orbit n) := Function.iterate_succ_apply' ..
      have cost : (orbit (n+1)).2.1 + (orbit (n+1)).2.2 =
          (orbit n).2.1 + (orbit n).2.2 + (turn (orbit n).1).2 := by
        rw [eq]
        simp only [advance]
        omega
      have bound := budget (n+1)
      have affordable : (turn (orbit n).1).2 ≤ t+1 := by omega
      obtain ⟨k,hk,round⟩ := roundTrip (orbit n).1 t affordable
      refine ⟨m+k, t+1-(turn (orbit n).1).2, by omega, by omega, ?_⟩
      rw [clock_add, hr, eq]
      exact round
  intro n halt
  obtain ⟨m,t,hm,_,hr⟩ := live n
  have stuck (k : ℕ) : run (n+k) = none := by
    induction k with
    | zero => exact halt
    | succ k ih => rw [← Nat.add_assoc, run, ih]; rfl
  have hs := stuck (m-n)
  rw [Nat.add_sub_of_le hm, hr] at hs
  contradiction

end OMA.R_bb6_ca_in_bouncer_R1
