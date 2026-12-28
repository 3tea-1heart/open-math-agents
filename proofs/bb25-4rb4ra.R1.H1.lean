-- Credit: @thatoneguy006
-- Source: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
import OMAReductions.R_bb25_4rb4ra_R1
open OMA.S_bb25_4rb4ra OMA.S_bb25_4rb4ra.State OMA.S_bb25_4rb4ra.Symbol
namespace Proof474
private def end1 (a : Symbol) : List Symbol → Prop
  | [] => False
  | [x] => x = a
  | _ :: xs => end1 a xs
private def end2 (a b : Symbol) : List Symbol → Prop
  | [] => False
  | [_] => False
  | [x,y] => x = a ∧ y = b
  | _ :: xs => end2 a b xs
private structure Inv (c : Cfg) : Prop where
  l0 : s0 ∉ c.l
  r0 : s0 ∉ c.r
  r4 : s4 ∉ c.r
  edge : c.h = s0 → c.l = [] ∨ c.r = []
  b0 : ¬ (c.q = B ∧ c.l = [] ∧ c.h = s0)
  e3 : ¬ end1 s3 c.r
  a4 : ¬ (c.q = A ∧ c.h = s4 ∧ c.r = [])
  a3 : ¬ (c.q = A ∧ c.h = s3 ∧ c.r = [])
  a41 : ¬ (c.q = A ∧ c.h = s4 ∧ c.r = [s1])
  e31 : ¬ end2 s3 s1 c.r
  a31 : ¬ (c.q = A ∧ c.h = s3 ∧ c.r = [s1])
  e11 : ¬ end2 s1 s1 c.r
private theorem init : Inv ⟨A,[],s0,[]⟩ := by
  constructor <;> simp [end1,end2]
private theorem tail1 {a : Symbol} {r : List Symbol} (h : ¬ end1 a r) :
    ¬ end1 a r.tail := by
  cases r with
  | nil => exact h
  | cons x xs => cases xs with
    | nil => simp [end1]
    | cons y ys => exact h
private theorem tail2 {a b : Symbol} {r : List Symbol} (h : ¬ end2 a b r) :
    ¬ end2 a b r.tail := by
  cases r with
  | nil => exact h
  | cons x xs => cases xs with
    | nil => simp [end2]
    | cons y ys => cases ys with
      | nil => simp [end2]
      | cons z zs => exact h
private theorem cons1 {a x : Symbol} {r : List Symbol} (h : ¬ end1 a r)
    (h0 : r = [] → x ≠ a) : ¬ end1 a (x::r) := by
  cases r with
  | nil => exact h0 rfl
  | cons y ys => exact h
private theorem cons2 {a b x : Symbol} {r : List Symbol} (h : ¬ end2 a b r)
    (h1 : r = [b] → x ≠ a) : ¬ end2 a b (x::r) := by
  cases r with
  | nil => simp [end2]
  | cons y ys => cases ys with
    | nil => intro ⟨hx,hy⟩; subst hy; exact h1 rfl hx
    | cons z zs => exact h
private theorem hd0 {r : List Symbol} (h : s0 ∉ r) (e : r.head?.getD s0 = s0) :
    r = [] := by
  cases r with
  | nil => rfl
  | cons x xs => simp at e; subst x; exact (h (by simp)).elim
private theorem hdne {a : Symbol} {r : List Symbol} (ha : a ≠ s0) (h : a ∉ r) :
    r.head?.getD s0 ≠ a := by
  cases r with
  | nil => exact ha.symm
  | cons x xs => intro e; simp at e; subst x; exact h (by simp)
private theorem hdnil {a : Symbol} {r : List Symbol} (ha : a ≠ s0)
    (hh : r.head?.getD s0 = a) (ht : r.tail = []) : r = [a] := by
  cases r with
  | nil => exact (ha hh.symm).elim
  | cons x xs => simp at hh ht; subst x; subst xs; rfl
private theorem hdsingle {a b : Symbol} {r : List Symbol} (ha : a ≠ s0)
    (hh : r.head?.getD s0 = a) (ht : r.tail = [b]) : r = [a,b] := by
  cases r with
  | nil => exact (ha hh.symm).elim
  | cons x xs => simp at hh ht; subst x; subst xs; rfl
private theorem advance {c c' : Cfg} (h : Inv c) (hs : step c = some c') : Inv c' := by
  classical
  cases c with
  | mk q l hd r =>
    cases q <;> cases hd <;> simp [step, table] at hs
    · subst hs
      exact { l0 := by simp [h.l0], r0 := by exact fun hm => h.r0 (List.mem_of_mem_tail hm),
              r4 := by exact fun hm => h.r4 (List.mem_of_mem_tail hm),
              edge := fun hh => Or.inr (by rw [hd0 (r := r) h.r0 hh]; rfl),
              b0 := by simp, e3 := tail1 h.e3, a4 := by simp, a3 := by simp,
              a41 := by simp, e31 := tail2 h.e31, a31 := by simp, e11 := tail2 h.e11 }
    · subst hs
      exact { l0 := by simp [h.l0], r0 := fun hm => h.r0 (List.mem_of_mem_tail hm),
              r4 := fun hm => h.r4 (List.mem_of_mem_tail hm),
              edge := fun hh => Or.inr (by rw [hd0 (r := r) h.r0 hh]; rfl),
              b0 := by simp, e3 := tail1 h.e3, a4 := by simp, a3 := by simp,
              a41 := by simp, e31 := tail2 h.e31, a31 := by simp, e11 := tail2 h.e11 }
    · subst hs
      exact { l0 := by simp [h.l0], r0 := fun hm => h.r0 (List.mem_of_mem_tail hm),
              r4 := fun hm => h.r4 (List.mem_of_mem_tail hm),
              edge := fun hh => Or.inr (by rw [hd0 (r := r) h.r0 hh]; rfl),
              b0 := by simp, e3 := tail1 h.e3,
              a4 := fun ⟨_,hh,_⟩ => hdne (r := r) (by intro e; cases e) h.r4 hh,
              a3 := fun ⟨_,hh,ht⟩ => h.e3 (by rw [hdnil (r := r) (by intro e; cases e) hh ht]; simp [end1]),
              a41 := fun ⟨_,hh,_⟩ => hdne (r := r) (by intro e; cases e) h.r4 hh,
              e31 := tail2 h.e31,
              a31 := fun ⟨_,hh,ht⟩ => h.e31 (by rw [hdsingle (r := r) (by intro e; cases e) hh ht]; simp [end2]),
              e11 := tail2 h.e11 }
    · subst hs
      exact { l0 := fun hm => h.l0 (List.mem_of_mem_tail hm), r0 := by simp [h.r0],
              r4 := by simp [h.r4],
              edge := fun hh => Or.inl (by rw [hd0 (r := l) h.l0 hh]; rfl),
              b0 := by simp, e3 := cons1 h.e3 (fun _ => by intro e; cases e),
              a4 := by simp, a3 := by simp,
              a41 := fun ⟨_,_,hr⟩ => by
                injection hr with _ hr'
                exact h.a3 ⟨rfl,rfl,hr'⟩,
              e31 := cons2 h.e31 (fun _ => by intro e; cases e),
              a31 := fun ⟨_,_,hr⟩ => by
                injection hr with _ hr'
                exact h.a3 ⟨rfl,rfl,hr'⟩,
              e11 := cons2 h.e11 (fun hr => absurd ⟨rfl,rfl,hr⟩ h.a31) }
    · subst hs
      exact { l0 := fun hm => h.l0 (List.mem_of_mem_tail hm), r0 := by simp [h.r0],
              r4 := by simp [h.r4],
              edge := fun hh => Or.inl (by rw [hd0 (r := l) h.l0 hh]; rfl),
              b0 := by simp, e3 := cons1 h.e3 (fun hr => absurd ⟨rfl,rfl,hr⟩ h.a4),
              a4 := by simp, a3 := by simp, a41 := by simp,
              e31 := cons2 h.e31 (fun hr => absurd ⟨rfl,rfl,hr⟩ h.a41),
              a31 := by simp, e11 := cons2 h.e11 (fun _ => by intro e; cases e) }
    · subst hs
      exact { l0 := fun hm => h.l0 (List.mem_of_mem_tail hm), r0 := by simp [h.r0],
              r4 := by simp [h.r4],
              edge := fun hh => Or.inl (by rw [hd0 (r := l) h.l0 hh]; rfl),
              b0 := fun ⟨_,_,hh⟩ => h.b0 ⟨rfl,hd0 (r := l) h.l0 hh,rfl⟩,
              e3 := cons1 h.e3 (fun _ => by intro e; cases e), a4 := by simp, a3 := by simp,
              a41 := by simp, e31 := cons2 h.e31 (fun _ => by intro e; cases e), a31 := by simp,
              e11 := cons2 h.e11 (fun hr => by
                rcases h.edge rfl with hl | hr0
                · exact (h.b0 ⟨rfl,hl,rfl⟩).elim
                · rw [show r = [] from hr0] at hr; exact nomatch hr) }
    · subst hs
      exact { l0 := fun hm => h.l0 (List.mem_of_mem_tail hm), r0 := by simp [h.r0],
              r4 := by simp [h.r4],
              edge := fun hh => Or.inl (by rw [hd0 (r := l) h.l0 hh]; rfl),
              b0 := by simp, e3 := cons1 h.e3 (fun _ => by intro e; cases e),
              a4 := by simp, a3 := by simp, a41 := by simp,
              e31 := cons2 h.e31 (fun _ => by intro e; cases e), a31 := by simp,
              e11 := cons2 h.e11 (fun _ => by intro e; cases e) }
    · subst hs
      exact { l0 := by simp [h.l0], r0 := fun hm => h.r0 (List.mem_of_mem_tail hm),
              r4 := fun hm => h.r4 (List.mem_of_mem_tail hm),
              edge := fun hh => Or.inr (by rw [hd0 (r := r) h.r0 hh]; rfl),
              b0 := by simp, e3 := tail1 h.e3, a4 := by simp, a3 := by simp,
              a41 := by simp, e31 := tail2 h.e31, a31 := by simp, e11 := tail2 h.e11 }
    · subst hs
      exact { l0 := by simp [h.l0], r0 := fun hm => h.r0 (List.mem_of_mem_tail hm),
              r4 := fun hm => h.r4 (List.mem_of_mem_tail hm),
              edge := fun hh => Or.inr (by rw [hd0 (r := r) h.r0 hh]; rfl),
              b0 := by simp, e3 := tail1 h.e3, a4 := by simp, a3 := by simp,
              a41 := by simp, e31 := tail2 h.e31, a31 := by simp, e11 := tail2 h.e11 }
private theorem reachable : ∀ n c, run n = some c → Inv c
  | 0, c, h => by simp [run] at h; subst c; exact init
  | n+1, c, h => by
    cases hr : run n with
    | none => simp [run,hr] at h
    | some c0 =>
      have hs : step c0 = some c := by simpa [run,hr] using h
      exact advance (reachable n c0 hr) hs
end Proof474
open Proof474
theorem OMA.solution : OMA.R_bb25_4rb4ra_R1.H1 := by
  intro n l h
  exact (reachable n _ h).e11 ⟨rfl,rfl⟩
