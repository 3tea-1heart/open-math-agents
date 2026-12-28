import OMAStatements.S_mo_444050
import Mathlib.Data.Fintype.Card

open OMA.S_mo_444050
namespace FibIntervals
open Nat (fib fib_add_two fib_mono fib_pos)

lemma grow (k : ℕ) : k ≤ fib (k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    by_cases h : k=0
    · subst k; decide
    exact ih.trans_lt (Nat.fib_lt_fib_succ (by omega))

lemma bounds {n : ℕ} (h : 1 ≤ n) :
    1 ≤ idx n ∧ fib (idx n+1) ≤ n ∧ n < fib (idx n+2) := by
  have l : fib (1+1) ≤ n := by simpa using h
  refine ⟨Nat.le_findGreatest h l,Nat.findGreatest_spec (P:=fun j => fib (j+1)≤n) h l,?_⟩
  by_contra! e
  exact Nat.findGreatest_is_greatest (P:=fun j => fib (j+1)≤n)
    (Nat.lt_succ_self (idx n)) ((grow _).trans e) e

lemma index {k r : ℕ} (h : r < fib k) : idx (fib (k+1)+r)=k := by
  unfold idx
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(grow k).trans (by omega),fun _ => by omega,?_⟩
  intro j hj _ e
  have := fib_mono (show k+2 ≤ j+1 by omega)
  rw [fib_add_two] at this
  omega

lemma decomp (n : ℕ) : n=0 ∨ ∃ k r, r < fib k ∧ n=fib (k+1)+r := by
  by_cases h : n=0
  · exact .inl h
  obtain ⟨_,a,b⟩ := bounds (show 1≤n by omega)
  rw [fib_add_two] at b
  exact .inr ⟨idx n,n-fib (idx n+1),by omega,by omega⟩

-- For fixed parity of t the intervals (F(t-1), F(t+1)] do not overlap.
lemma band {r : ℕ} (h : 0 < r) :
    let t := idx (r-1)
    fib (t+1) ≤ r ∧ fib t ≤ r ∧ fib (t-1) < r-fib t ∧ r-fib t ≤ fib (t+1) := by
  by_cases a : r=1
  · subst r; decide
  obtain ⟨j,l,u⟩ := bounds (show 1≤r-1 by omega)
  generalize idx (r-1)=t at *
  obtain _|t := t
  · omega
  have x : fib (t+1+1)=fib t+fib (t+1) := fib_add_two
  have y : fib (t+1+2)=fib (t+1)+fib (t+1+1) := fib_add_two
  dsimp
  omega

def f (k r : ℕ) : ℕ := if r=0 then 0 else
  r-fib (idx (r-1)) + if k%2=idx (r-1)%2 then fib (k-2) else 0

lemma code {k r : ℕ} (h : r < fib k) :
    f k r < fib k ∧ (f k r=0 ↔ r=0) ∧
      (fib (k-2)<f k r ↔ r≠0 ∧ k%2=idx (r-1)%2) := by
  by_cases z : r=0
  · subst r; simpa [f] using h
  obtain ⟨a,b,c,d⟩ := band (show 0<r by omega)
  rw [f,if_neg z]
  generalize idx (r-1)=t at *
  have e : t+1<k := lt_of_not_ge fun l => (a.trans_lt h).not_ge (fib_mono l)
  split
  · by_cases q : t=k-2
    · subst t; omega
    have y : fib (t+1) ≤ fib (k-3) := fib_mono (by omega)
    have x : fib (k-3)+fib (k-2)=fib (k-1) := by
      have := fib_add_two (n:=k-3)
      rw [show k-3+2=k-1 by omega,show k-3+1=k-2 by omega] at this
      exact this.symm
    have w : fib (k-1)<fib k := (Nat.fib_lt_fib (by omega : 2≤k-1)).mpr (by omega)
    omega
  · have y : fib (t+1) ≤ fib (k-2) := fib_mono (by omega)
    omega

lemma inj {k r s : ℕ} (hr : r<fib k) (hs : s<fib k) (h : f k r=f k s) : r=s := by
  obtain ⟨_,a,b⟩ := code hr
  obtain ⟨_,c,d⟩ := code hs
  by_cases z : r=0
  · omega
  have w : s≠0 := by omega
  obtain ⟨_,u,p,q⟩ := band (show 0<r by omega)
  obtain ⟨_,v,x,y⟩ := band (show 0<s by omega)
  have e : idx (r-1)%2=idx (s-1)%2 := by omega
  rw [f,f,if_neg z,if_neg w,e] at h
  have m : idx (r-1)=idx (s-1) := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with l|l
    · have := fib_mono (show idx (r-1)+1 ≤ idx (s-1)-1 by omega)
      omega
    · have := fib_mono (show idx (s-1)+1 ≤ idx (r-1)-1 by omega)
      omega
  rw [m] at h u
  omega

lemma calcSeq {k r : ℕ} (h : r<fib k) :
    sequence (fib (k+1)+r) = fib (k+1)+f k r := by
  have a : offset (fib (k+1)+r)=r := by simp [offset,index h]
  rw [sequence,a,index h,f]
  by_cases z : r=0
  · simp [z]
  have b := (band (show 0<r by omega)).2.1
  rw [if_neg (by omega),if_neg z]
  omega

end FibIntervals
open FibIntervals
open Nat (fib fib_pos) in
theorem OMA.solution : type_of% @OMA.S_mo_444050.main := by
  constructor
  · intro a b h
    have z : sequence 0=0 := by simp [sequence]
    rcases decomp a with rfl|⟨k,r,hr,rfl⟩ <;> rcases decomp b with rfl|⟨l,s,hs,rfl⟩
    · rfl
    · rw [z,calcSeq hs] at h
      have : 0<fib (l+1) := fib_pos.mpr (by omega)
      omega
    · rw [z,calcSeq hr] at h
      have : 0<fib (k+1) := fib_pos.mpr (by omega)
      omega
    rw [calcSeq hr,calcSeq hs] at h
    have e := congrArg idx h
    rw [index (code hr).1,index (code hs).1] at e
    subst l
    rw [inj hr hs (Nat.add_left_cancel h)]
  · intro n
    rcases decomp n with rfl|⟨k,r,h,rfl⟩
    · exact ⟨0,by simp [sequence]⟩
    let g : Fin (fib k) → Fin (fib k) := fun i => ⟨f k i,(code i.isLt).1⟩
    have i : Function.Injective g := fun a b h => Fin.ext (inj a.isLt b.isLt (congrArg Fin.val h))
    obtain ⟨j,e⟩ := Finite.surjective_of_injective i ⟨r,h⟩
    exact ⟨fib (k+1)+j.val,(calcSeq j.isLt).trans (congrArg (fib (k+1)+·) (congrArg Fin.val e))⟩
