import OMAStatements.S_bb25_4ra2rb
import Mathlib

namespace OMA.R_bb25_4ra2rb_R1
open OMA.S_bb25_4ra2rb
open State Symbol

-- Either route into B scanning 3 just before the suffix 32 would cause
-- A3, B2, halt. Isolate the two kinds of right move into that position.
def H1 : Prop := ∀ n l a, run n = some ⟨A,l,a,[s3,s3,s2]⟩ →
  a ≠ s0 ∧ a ≠ s3

def H2 : Prop := ∀ n l, run n ≠ some ⟨B,l,s4,[s3,s3,s2]⟩

theorem main : H1 → H2 → type_of% @OMA.S_bb25_4ra2rb.main := by
  intro ha hb
  let R (r : List Symbol) := ∀ (u : List Symbol) a t, r = u ++ a :: t →
    a ≠ s0 ∧ (a = s2 ↔ t = []) ∧ (t = [s2] → a = s3)
  have nilR : R [] := by
    intro u a t e
    cases u <;> simp at e
  have push (a : Symbol) (t : List Symbol) (ht : R t) (nz : a ≠ s0)
      (end2 : a = s2 ↔ t = []) (pen : t = [s2] → a = s3) : R (a::t) := by
    intro u b v e
    cases u with
    | nil =>
      change a::t = b::v at e
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨nz,end2,pen⟩
    | cons c u => exact ht u b v (List.cons.inj e).2
  let I (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol) :=
    R r ∧
    (q = B → h ≠ s2 ∧ (h = s0 → r = [])) ∧
    (r = [] → ((q = A ∧ (h = s2 ∨ (h = s0 ∧ l.headD s0 ≠ s2))) ∨
      (q = B ∧ h = s0 ∧ l.headD s0 = s1 ∧ l.tail.headD s0 ≠ s2))) ∧
    (r = [s2] → q = B ∧ (h = s3 ∨ (h = s1 ∧ l.headD s0 ≠ s2))) ∧
    (r = [s3,s2] → h ≠ s2 ∧ (q = B → h ≠ s3))
  have inv (n : ℕ) : ∃ q l h r, run n = some ⟨q,l,h,r⟩ ∧ I q l h r := by
    induction n with
    | zero => exact ⟨A, [], s0, [], rfl, by simp [I,nilR]⟩
    | succ n ih =>
      obtain ⟨q,l,h,r,old,hr,live,edge,last,near⟩ := ih
      have nxt : run (n+1) = step ⟨q,l,h,r⟩ := by rw [run, old] <;> rfl
      rw [nxt]
      have pop (a : Symbol) (t : List Symbol) (e : r = a :: t) :
          R t ∧ a ≠ s0 ∧ (a = s2 ↔ t = []) ∧ (t = [s2] → a = s3) := by
        refine ⟨?_,hr [] a t e⟩
        intro u b v ev
        exact hr (a :: u) b v (by rw [e,ev] <;> rfl)
      have rightA (w : Symbol) (hw : w ≠ s2) (avoid : r ≠ [s3,s2]) :
          I A (w::l) (r.headD s0) r.tail := by
        cases e : r with
        | nil => simp [I,nilR,hw]
        | cons a t =>
          obtain ⟨ht,_,et,pen⟩ := pop a t e
          change I A (w::l) a t
          refine ⟨ht, by simp, fun eq => .inl ⟨rfl,.inl (et.mpr eq)⟩, ?_, ?_⟩
          · intro eq
            exact (avoid (by rw [e,pen eq,eq])).elim
          · intro eq
            exact ⟨fun ea => by simp [eq] at et; exact et ea, by simp⟩
      have rightB (w : Symbol) (start : r = [] → w = s1 ∧ l.headD s0 ≠ s2)
          (notLast : r ≠ [s2]) (avoid : r ≠ [s3,s3,s2]) :
          I B (w::l) (r.headD s0) r.tail := by
        cases e : r with
        | nil =>
          obtain ⟨hw,hl⟩ := start e
          change I B (w::l) s0 []
          exact ⟨nilR, by simp, fun _ => .inr ⟨rfl,rfl,hw,hl⟩, by simp, by simp⟩
        | cons a t =>
          obtain ⟨ht,nz,et,pen⟩ := pop a t e
          have ne : t ≠ [] := by
            intro eq
            exact notLast (by rw [e,et.mpr eq,eq])
          have na : a ≠ s2 := fun ea => ne (et.mp ea)
          change I B (w::l) a t
          refine ⟨ht,fun _ => ⟨na,fun e0 => (nz e0).elim⟩,fun et' => (ne et').elim,
            fun eq => ⟨rfl,.inl (pen eq)⟩,fun eq => ⟨na,fun _ ea => ?_⟩⟩
          exact avoid (by rw [e,ea,eq])
      have leftA (w : Symbol) (hw : w ≠ s0) (hw' : w ≠ s2) (nonempty : r ≠ [])
          (pen : r = [s2] → w = s3 ∧ l.headD s0 ≠ s2) :
          I A l.tail (l.headD s0) (w::r) := by
        have ht := push w r hr hw (by simp [hw',nonempty]) (fun e => (pen e).1)
        refine ⟨ht,by simp,by simp,by simp [hw'],fun eq => ?_⟩
        exact ⟨(pen (List.cons.inj eq).2).2,by simp⟩
      cases q with
      | A =>
        have nl : r ≠ [s2] := fun e => by have := (last e).1; contradiction
        cases h with
        | s0 =>
          refine ⟨B,s1::l,r.headD s0,r.tail,rfl,rightB s1 ?_ nl ?_⟩
          · intro e
            simpa using edge e
          · intro e
            subst r
            exact (ha n l s0 old).1 rfl
        | s1 =>
          exact ⟨A,l.tail,l.headD s0,s4::r,rfl,leftA s4 (by simp) (by simp)
            (fun e => by simpa using edge e) (fun e => (nl e).elim)⟩
        | s2 =>
          exact ⟨A,s1::l,r.headD s0,r.tail,rfl,rightA s1 (by simp) (fun e => (near e).1 rfl)⟩
        | s3 =>
          refine ⟨B,s1::l,r.headD s0,r.tail,rfl,rightB s1 ?_ nl ?_⟩
          · intro e
            have bad := edge e
            simp at bad
          · intro e
            subst r
            exact (ha n l s3 old).2 rfl
        | s4 =>
          exact ⟨A,l.tail,l.headD s0,s1::r,rfl,leftA s1 (by simp) (by simp)
            (fun e => by simpa using edge e) (fun e => (nl e).elim)⟩
      | B =>
        cases h with
        | s0 =>
          have er := (live rfl).2 rfl
          subst r
          have el : l.headD s0 = s1 ∧ l.tail.headD s0 ≠ s2 := by simpa using edge rfl
          have ht := push s2 [] nilR (by simp) (by simp) (by simp)
          refine ⟨B,l.tail,l.headD s0,[s2],rfl,?_⟩
          rw [el.1]
          exact ⟨ht,by simp,by simp,fun _ => ⟨rfl,.inr ⟨rfl,el.2⟩⟩,by simp⟩
        | s1 =>
          refine ⟨A,l.tail,l.headD s0,s3::r,rfl,leftA s3 (by simp) (by simp) ?_ ?_⟩
          · intro e
            simpa using edge e
          · intro e
            simpa using last e
        | s2 => exact ((live rfl).1 rfl).elim
        | s3 =>
          exact ⟨A,s4::l,r.headD s0,r.tail,rfl,rightA s4 (by simp)
            (fun e => (near e).2 rfl rfl)⟩
        | s4 =>
          refine ⟨B,s2::l,r.headD s0,r.tail,rfl,rightB s2 ?_ ?_ ?_⟩
          · intro e
            have bad := edge e
            simp at bad
          · intro e
            simpa using last e
          · intro e
            subst r
            exact hb n l old
  intro n
  obtain ⟨q,l,h,r,e,_⟩ := inv n
  rw [e]
  exact Option.some_ne_none _

end OMA.R_bb25_4ra2rb_R1
