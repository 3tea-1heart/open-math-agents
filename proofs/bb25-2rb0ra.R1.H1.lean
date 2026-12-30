import OMAReductions.R_bb25_2rb0ra_R1

-- Step bb25-2rb0ra.R1.H1: hypothesis H1 of reduction bb25-2rb0ra.R1
-- Credit: @asher-lanzone
-- H1 := ∀ n l r, run n = some ⟨A, l, s1, r⟩ → r.headD s0 ≠ s4

open OMA.S_bb25_2rb0ra State Symbol

private def GoodR : List Symbol → Prop
  | [] => True
  | [_] => True
  | x :: y :: t => (y = s4 → x = s3 ∨ x = s4) ∧ GoodR (y :: t)

private def CfgInv (c : Cfg) : Prop :=
  s3 ∉ c.l ∧ s4 ∉ c.l ∧ GoodR c.r ∧
  (c.q = A → c.h = s3 → c.l.headD s0 ≠ s1) ∧
  (c.r.headD s0 = s4 → (c.q = A → c.h ≠ s1) ∧ (c.q = B → c.h = s3 ∨ c.h = s4))

private lemma goodR_tail {r : List Symbol} (hr : GoodR r) : GoodR r.tail := by
  match r with
  | [] | [_] => trivial
  | _ :: _ :: _ => exact hr.2

private lemma goodR_head_of_tail {r : List Symbol} (hr : GoodR r) (h4 : r.tail.headD s0 = s4) :
    r.headD s0 = s3 ∨ r.headD s0 = s4 := by
  match r with
  | [] | [_] => simp at h4
  | _ :: y :: _ =>
    simp only [List.tail_cons, List.headD_cons] at h4 ⊢
    exact hr.1 h4

private lemma headD_ne_of_not_mem {l : List Symbol} {x : Symbol} (hx : x ≠ s0) (hm : x ∉ l) :
    l.headD s0 ≠ x := by
  cases l with
  | nil => exact hx.symm
  | cons a t =>
    simp only [List.headD_cons]
    intro h
    exact hm (by simp [h])

private lemma inv_step {c c' : Cfg} (hc : CfgInv c) (hs : step c = some c') : CfgInv c' := by
  obtain ⟨q, l, h, r⟩ := c
  obtain ⟨hl3, hl4, hgr, ha3, hr4⟩ := hc
  dsimp only at hl3 hl4 hgr ha3 hr4
  have htl3 : s3 ∉ l.tail := fun hm => hl3 (List.mem_of_mem_tail hm)
  have htl4 : s4 ∉ l.tail := fun hm => hl4 (List.mem_of_mem_tail hm)
  have hhead3 : l.headD s0 ≠ s3 := headD_ne_of_not_mem (by simp) hl3
  cases q <;> cases h <;> simp only [step, table, Option.some.injEq] at hs
  · subst hs
    refine ⟨by simp [hl3], by simp [hl4], goodR_tail hgr, by simp, fun h4 => ?_⟩
    exact ⟨by simp, fun _ => goodR_head_of_tail hgr h4⟩
  · subst hs
    refine ⟨by simp [hl3], by simp [hl4], goodR_tail hgr, by simp, fun h4 => ?_⟩
    refine ⟨fun _ => ?_, by simp⟩
    rcases goodR_head_of_tail hgr h4 with h' | h' <;> rw [h'] <;> simp
  · subst hs
    refine ⟨htl3, htl4, ?_, by simp, by simp⟩
    cases r with
    | nil => trivial
    | cons x t => exact ⟨fun _ => Or.inl rfl, hgr⟩
  · subst hs
    refine ⟨htl3, htl4, ?_, fun _ h' => (hhead3 h').elim, fun _ => ?_⟩
    · cases r with
      | nil => trivial
      | cons x t => exact ⟨fun _ => Or.inr rfl, hgr⟩
    · exact ⟨fun _ => ha3 rfl rfl, by simp⟩
  · simp at hs
  · subst hs
    refine ⟨htl3, htl4, ?_, fun _ h' => (hhead3 h').elim, by simp⟩
    cases r with
    | nil => trivial
    | cons x t =>
      refine ⟨fun hx => ?_, hgr⟩
      have hbad := (hr4 (by simpa using hx)).2 rfl
      simp at hbad
  · subst hs
    refine ⟨by simp [hl3], by simp [hl4], goodR_tail hgr, by simp, fun h4 => ?_⟩
    exact ⟨by simp, fun _ => goodR_head_of_tail hgr h4⟩
  · subst hs
    refine ⟨htl3, htl4, ?_, fun _ h' => (hhead3 h').elim, by simp⟩
    cases r with
    | nil => trivial
    | cons x t =>
      refine ⟨fun hx => ?_, hgr⟩
      have hbad := (hr4 (by simpa using hx)).2 rfl
      simp at hbad
  · subst hs
    refine ⟨by simp [hl3], by simp [hl4], goodR_tail hgr, by simp, fun h4 => ?_⟩
    exact ⟨by simp, fun _ => goodR_head_of_tail hgr h4⟩
  · subst hs
    refine ⟨by simp [hl3], by simp [hl4], goodR_tail hgr, by simp, fun h4 => ?_⟩
    refine ⟨fun _ => ?_, by simp⟩
    rcases goodR_head_of_tail hgr h4 with h' | h' <;> rw [h'] <;> simp

private lemma inv_run (n : ℕ) : ∀ c : Cfg, run n = some c → CfgInv c := by
  induction n with
  | zero =>
    intro c hc
    simp only [run, Option.some.injEq] at hc
    subst hc
    simp [CfgInv, GoodR]
  | succ n ih =>
    intro c hc
    rw [run] at hc
    cases hprev : run n with
    | none => simp [hprev] at hc
    | some c0 =>
      rw [hprev] at hc
      exact inv_step (ih c0 hprev) hc

theorem OMA.solution : OMA.R_bb25_2rb0ra_R1.H1 := by
  intro n l r hrun h4
  have hinv := inv_run n ⟨A, l, s1, r⟩ hrun
  exact (hinv.2.2.2.2 h4).1 rfl rfl
