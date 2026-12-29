import OMAReductions.R_oeis_a397619_R1_H2_R1
import Mathlib

/-
# Growing alternating prime cycles by cutting two edges

Credit: @retiredrats
Source: https://oeis.org/A397619
Source: https://oeis.org/A398356

Starting from the cycle criterion of @i-qedaudit, this reduction
only requires a particular kind of insertion on the *old* cycle.
Cut two edges with the same orientation. The two new labels can
then be inserted without asking for a prime edge between them.
All Lean vertices are zero based.
-/
namespace OMA.R_oeis_a397619_R1_H2_R1_H1_R2

open OMA.R_oeis_a397619_R1_H2_R1

/-- Transfer two disjoint paths to one cycle by reversing the second
path. All four external edges are specified individually. -/
theorem splice {R : ℕ → ℕ → Prop} (symm : ∀ x y, R x y → R y x)
    (a b c d u v : ℕ) (xs ys : List ℕ)
    (one : ((a::xs)++[b]).IsChain R) (two : ((c::ys)++[d]).IsChain R)
    (bv : R b v) (vd : R v d) (cu : R c u) (ua : R u a) :
    ((((a::xs)++[b])++[v]++((c::ys)++[d]).reverse++[u])++[a]).IsChain R := by
  have rev : ((c::ys)++[d]).reverse.IsChain R :=
    List.isChain_reverse.mpr (two.imp (fun {x y} h => symm x y h))
  have left := one.append (List.isChain_singleton v) (by
    intro x hx y hy
    rw [List.getLast?_append] at hx
    simp at hx hy
    subst x
    subst y
    exact bv)
  have both := left.append rev (by
    intro x hx y hy
    rw [List.getLast?_append] at hx
    simp at hx hy
    subst x
    subst y
    exact vd)
  have last := both.append (List.isChain_singleton u) (by
    simpa only [List.getLast?_append, List.head?_singleton, List.getLast?_reverse,
      List.head?_append, List.head?_cons, Option.some_or, Option.mem_some_iff,
      forall_eq, forall_eq'] using cu)
  exact last.append (List.isChain_singleton a) (by
    intro x hx y hy
    rw [List.getLast?_append] at hx
    simp at hx hy
    subst x
    subst y
    exact ua)

theorem insert_perm {m : ℕ} (s t : List ℕ) (hp : (s++t).Perm (List.range m)) :
    (s++[m+1]++t.reverse++[m]).Perm (List.range (m+2)) := by
  have move : (s++[m+1]++t.reverse++[m]).Perm (s++t.reverse++[m]++[m+1]) := by
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁:=[m+1]) (l₂:=t.reverse++[m])).append_left s)
  have old := (t.reverse_perm.append_left s).trans hp
  rw [List.range_succ,List.range_succ]
  exact move.trans ((old.append_right [m]).append_right [m+1])

/-- A spanning cycle at the exact first size needed by the parent. -/
def H1 : Prop := ∃ (a : ℕ) (t : List ℕ), (a::t).Perm (List.range 5000) ∧
  ((a::t)++[a]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1))

/-- At every even size admitting a spanning cycle, some such cycle
has two directed edges (b,c) and (d,a) at which to make a cut. -/
def H2 : Prop :=
  ∀ n : ℕ, 2500 ≤ n →
    let m := 2*n
    let R := fun i j : ℕ => Nat.Prime (i.succ*j.succ+1)
    (∃ (x : ℕ) (w : List ℕ), (x::w).Perm (List.range m) ∧
       ((x::w)++[x]).IsChain R) →
    ∃ (a b c d : ℕ) (xs ys : List ℕ),
      let s := (a::xs)++[b]
      let t := (c::ys)++[d]
      (s++t).Perm (List.range m) ∧ ((s++t)++[a]).IsChain R ∧
      R b (m+1) ∧ R (m+1) d ∧ R c m ∧ R m a

theorem extend (step : H2) (n : ℕ) (hn : 2500 ≤ n)
    (old : ∃ (x : ℕ) (w : List ℕ), (x::w).Perm (List.range (2*n)) ∧
      ((x::w)++[x]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1))) :
    ∃ (x : ℕ) (w : List ℕ), (x::w).Perm (List.range (2*(n+1))) ∧
      ((x::w)++[x]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1)) := by
  obtain ⟨a,b,c,d,xs,ys,perm,cycle,bv,vd,cu,ua⟩ := step n hn old
  let R := fun i j : ℕ => Nat.Prime (i.succ*j.succ+1)
  have symm : ∀ i j, R i j → R j i := by
    intro i j h
    dsimp [R] at h ⊢
    rwa [Nat.mul_comm]
  let s := (a::xs)++[b]
  let t := (c::ys)++[d]
  have parts : (s++t).IsChain R := cycle.left_of_append
  have chain := splice symm a b c d (2*n) (2*n+1) xs ys
    parts.left_of_append parts.right_of_append bv vd cu ua
  rw [show 2*(n+1) = 2*n+2 by omega]
  exact ⟨a,xs++[b]++[2*n+1]++t.reverse++[2*n],insert_perm s t perm,chain⟩

/-- This construction actually allows every endpoint, even or odd. -/
theorem endpoint (base : H1) (step : H2) (n : ℕ) (hn : 2500 ≤ n)
    (v : ℕ) (hv : v < 2*n) :
    ∃ l : List ℕ, (l++[v]).Perm (List.range (2*n)) ∧
      (l++[v]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1)) := by
  have cycles : ∀ j : ℕ, 2500 ≤ j →
      ∃ (x : ℕ) (w : List ℕ), (x::w).Perm (List.range (2*j)) ∧
        ((x::w)++[x]).IsChain (fun a b : ℕ => Nat.Prime (a.succ*b.succ+1)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact base
    | succ j hj ih => exact extend step j hj ih
  obtain ⟨a,t,p,c⟩ := cycles n hn
  obtain ⟨l,perm,chain⟩ := cut_cycle c (p.mem_iff.mpr (List.mem_range.mpr hv))
  exact ⟨l,perm.trans p,chain⟩

theorem main : H1 → H2 → OMA.R_oeis_a397619_R1_H2_R1.H1 := by
  intro base step n hn a b ha _ _
  obtain ⟨l,p,c⟩ := endpoint base step n (by omega) (2*a+1) (by omega)
  exact ⟨2*a+1,l,Or.inl rfl,p,c⟩

end OMA.R_oeis_a397619_R1_H2_R1_H1_R2
