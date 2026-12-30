import OMAReductions.R_bb25_peculiar_pattern_R1

-- Credit: @ckpxgfnksd-max
-- Machine: https://wiki.bbchallenge.org/wiki/BB(2,5)#Holdouts
-- Parent: @TheBeems, #394369.

namespace OMA.R_bb25_peculiar_pattern_R1_H2_R1
open OMA.S_bb25_peculiar_pattern State Symbol

/-- At the edge of the explicit right tape, B reading 2 cannot see exactly two 1s. -/
def H1 : Prop :=
  ∀ (n : ℕ) (l : List Symbol), run n ≠ some ⟨B, l, s2, [s1, s1]⟩

/-- In the interior, exclude the four-cell window B(2) 1 1 0. -/
def H2 : Prop :=
  ∀ (n : ℕ) (l t : List Symbol), run n ≠ some ⟨B, l, s2, s1 :: s1 :: s0 :: t⟩

lemma blank_left {l : List Symbol} (hl : s0 ∉ l) (h : l.headD s0 = s0) :
    l.tail.headD s0 ≠ s4 := by
  cases l with
  | nil => simp
  | cons a t =>
    change a = s0 at h
    exact (hl (List.mem_cons.mpr (.inl h.symm))).elim

/-- A right move onto the first 1 of a pair after a 2 is the only
transition where the two new hypotheses enter. -/
private lemma pair (edge : H1) (inside : H2) {n : ℕ} {l r : List Symbol}
    (e : run n = some ⟨B, l, s2, r⟩) (h : r.headD s0 = s1)
    (j : r.tail.headD s0 = s1) : r.tail.tail.headD s0 ≠ s0 := by
  rintro bad
  match r with
  | [] => contradiction
  | [_] => contradiction
  | a :: b :: t =>
    change a = s1 at h
    change b = s1 at j
    subst a b
    cases t with
    | nil => exact edge n l e
    | cons c t =>
      change c = s0 at bad
      subst c
      exact inside n l t e

/-- In fact every 2 anywhere in the right stack is followed by a run
of zero or more 2s and a 1. No assumption of an infinite run is needed. -/
theorem main : H1 → H2 → OMA.R_bb25_peculiar_pattern_R1.H2 := by
  intro edge inside
  let safe (r : List Symbol) := ∃ k : ℕ, ∃ t : List Symbol,
    r = List.replicate k s2 ++ s1 :: t
  let good (r : List Symbol) := ∀ p x t, r = p ++ x :: t →
    x ≠ s3 ∧ x ≠ s4 ∧ (x = s2 → safe t)
  have push {x : Symbol} {r : List Symbol} (hr : good r)
      (a : x ≠ s3) (b : x ≠ s4) (c : x = s2 → safe r) : good (x :: r) := by
    rintro (_ | ⟨y,p⟩) z t e
    · obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact ⟨a,b,c⟩
    · exact hr p z t (List.cons.inj e).2
  have two {r : List Symbol} (hr : good r)
      (h : r.headD s0 = s1 ∨ r.headD s0 = s2) : safe r := by
    cases r with
    | nil => simp at h
    | cons x r =>
      change x = s1 ∨ x = s2 at h
      rcases h with rfl | rfl
      · exact ⟨0, r, rfl⟩
      · obtain ⟨k,t,hk⟩ := (hr [] s2 r rfl).2.2 rfl
        exact ⟨k+1, t, by rw [hk, List.replicate_succ, List.cons_append]⟩
  let near (l : List Symbol) := l.headD s0 = s2 ∧ l.tail.headD s0 ≠ s4
  -- The left guards ensure that B reading 3 steps onto a 2.
  -- Thus writing a 0 on the right cannot feed an A reading 3.
  let inv (q : State) (l : List Symbol) (h : Symbol) (r : List Symbol) :=
    s0 ∉ l ∧ good r ∧
    match q with
    | A =>
      (h = s0 → l.headD s0 ≠ s4) ∧
      (h = s1 → r.headD s0 = s0 → near l) ∧
      (h = s2 → r.headD s0 = s0 → l.headD s0 ≠ s4) ∧
      (h = s3 → r.headD s0 = s1 ∨ r.headD s0 = s2) ∧
      (h = s4 → r.headD s0 = s1 → r.tail.headD s0 ≠ s0)
    | B =>
      (h = s0 → (l.headD s0 = s1 → l.tail.headD s0 ≠ s4) ∧
        (l.headD s0 = s3 → near l.tail)) ∧
      (h = s1 → r.headD s0 = s1 → r.tail.headD s0 = s0 → l.headD s0 ≠ s4) ∧
      (h = s3 → near l)
  have all (n : ℕ) : ∀ q l h r, run n = some ⟨q,l,h,r⟩ → inv q l h r := by
    induction n with
    | zero =>
      intro q l h r e
      simp only [run, Option.some.injEq, Cfg.mk.injEq] at e
      rcases e with ⟨rfl,rfl,rfl,rfl⟩
      simp [inv, good]
    | succ n ih =>
      intro q' l' h' r' e
      rw [run] at e
      cases old : run n with
      | none => simp [old] at e
      | some c =>
        obtain ⟨q,l,h,r⟩ := c
        obtain ⟨hl,hr,guards⟩ := ih q l h r old
        have tl : s0 ∉ l.tail := fun a => hl (List.mem_of_mem_tail a)
        have tr : good r.tail := by
          intro p x t a
          cases r with
          | nil => simp at a
          | cons y r => exact hr (y :: p) x t (congrArg (List.cons y) a)
        have hd : r.headD s0 ≠ s3 ∧ r.headD s0 ≠ s4 := by
          cases r with
          | nil => simp
          | cons x t => exact ⟨(hr [] x t rfl).1, (hr [] x t rfl).2.1⟩
        have zero : good (s0 :: r) := push hr (by simp) (by simp) (by simp)
        have one : good (s1 :: r) := push hr (by simp) (by simp) (by simp)
        rw [old] at e
        change step ⟨q,l,h,r⟩ = some ⟨q',l',h',r'⟩ at e
        cases q with
        | A =>
          obtain ⟨a,b,c,d,f⟩ := guards
          cases h <;> simp only [step, table, Option.some.injEq, Cfg.mk.injEq] at e <;>
            rcases e with ⟨rfl,rfl,rfl,rfl⟩
          · exact ⟨by simp [hl], tr, fun _ => ⟨fun _ => a rfl, by simp⟩,
              by simp, fun t => (hd.1 t).elim⟩
          · exact ⟨by simp [hl], tr, fun t => ⟨by simp, fun _ => b rfl t⟩,
              by simp, fun t => (hd.1 t).elim⟩
          · refine ⟨tl,one,blank_left hl,by simp,by simp,by simp,?_⟩
            exact fun t _ u => c rfl u t
          · exact ⟨tl,push hr (by simp) (by simp) (fun _ => two hr (d rfl)),
              blank_left hl,by simp,by simp,by simp,by simp⟩
          · exact ⟨by simp [hl],tr,by simp,fun t u => (f rfl t u).elim,by simp,
              fun t => (hd.1 t).elim,fun t => (hd.2 t).elim⟩
        | B =>
          obtain ⟨a,b,c⟩ := guards
          cases h <;> simp only [step, table, Option.some.injEq, Cfg.mk.injEq] at e
          · rcases e with ⟨rfl,rfl,rfl,rfl⟩
            refine ⟨tl,one,?_,fun t _ _ => (a rfl).1 t,(a rfl).2⟩
            intro t
            cases l with
            | nil => simp
            | cons x xs =>
              exact (hl (List.mem_cons.mpr (.inl (Eq.symm (show x = s0 from t))))).elim
          · rcases e with ⟨rfl,rfl,rfl,rfl⟩
            exact ⟨by simp [hl],tr,by simp,fun t u => ⟨rfl,b rfl t u⟩,by simp,
              fun t => (hd.1 t).elim,fun t => (hd.2 t).elim⟩
          · rcases e with ⟨rfl,rfl,rfl,rfl⟩
            exact ⟨by simp [hl],tr,by simp,fun t u v => (pair edge inside old t u v).elim,
              fun t => (hd.1 t).elim⟩
          · rcases e with ⟨rfl,rfl,rfl,rfl⟩
            obtain ⟨first,next⟩ := c rfl
            rw [first]
            exact ⟨tl,zero,by simp,by simp,fun _ _ => next,by simp,by simp⟩
          · contradiction
  intro n l r e
  exact ((all n A l s1 (s2 :: r) e).2.1 [] s2 r rfl).2.2 rfl

end OMA.R_bb25_peculiar_pattern_R1_H2_R1
