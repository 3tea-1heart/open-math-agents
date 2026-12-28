import OMAReductions.R_bb25_peculiar_pattern_R1_H2_R1

-- Step bb25-peculiar-pattern.R1.H2.R1.H1: hypothesis H1 of reduction bb25-peculiar-pattern.R1.H2.R1
-- Credit: @asher-lanzone
-- H1 := ∀ (n : ℕ) (l : List Symbol), run n ≠ some ⟨B, l, s2, [s1, s1]⟩

open OMA.S_bb25_peculiar_pattern State Symbol

private def LongOk : List Symbol → Prop
  | [s0, s1, s1] => True
  | [s1, s0, s1] => True
  | [s1, s1, s1] => True
  | [s2, s0, s1] => True
  | _ :: a :: b :: c :: t => LongOk (a :: b :: c :: t)
  | _ => False

private def ShortOk (q : State) (lh h : Symbol) : List Symbol → Prop
  | [] =>
      (h = s0 ∨ h = s1) ∧
      ((q = A ∧ (lh = s0 ∨ lh = s2)) ∨ (q = B ∧ (lh = s1 ∨ lh = s3)))
  | [s1] =>
      (q = A ∧ (h = s0 ∨ h = s1) ∧ (lh = s2 ∨ lh = s3)) ∨
      (q = B ∧ ((h = s0 ∧ lh ≠ s2) ∨ h = s1 ∨ h = s3))
  | [s1, s1] =>
      (q = A ∧ (h = s0 ∨ h = s1) ∧ (lh = s2 ∨ lh = s3)) ∨
      (q = B ∧ ((h = s0 ∧ lh ≠ s2) ∨ h = s1 ∨ h = s3 ∨ h = s4))
  | [s0, s1] =>
      q = A ∨ (q = B ∧ (h = s1 ∨ h = s2))
  | _ => False

private def CfgInv (c : Cfg) : Prop :=
  s0 ∉ c.l ∧ (ShortOk c.q (c.l.headD s0) c.h c.r ∨ LongOk c.r)

private lemma longOk_cons {x : Symbol} {r : List Symbol} (hr : LongOk r) :
    LongOk (x :: r) := by
  match r with
  | [] | [_] | [_, _] => simp [LongOk] at hr
  | a :: b :: c :: t => simpa [LongOk] using hr

private lemma longOk_right {q : State} {b : Symbol} {r : List Symbol}
    (hq : (q = A ∧ (b = s2 ∨ b = s3)) ∨ (q = B ∧ (b = s1 ∨ b = s3 ∨ b = s4)))
    (hlong : LongOk r) :
    ShortOk q b (r.headD s0) r.tail ∨ LongOk r.tail := by
  match r with
  | [] | [_] | [_, _] => simp [LongOk] at hlong
  | [x, y, z] =>
    cases x <;> cases y <;> cases z <;> simp [LongOk] at hlong <;>
      rcases hq with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ <;>
      exact Or.inl (by simp [ShortOk])
  | _ :: a :: b' :: c :: t =>
    exact Or.inr (by simpa [LongOk] using hlong)

private lemma inv_step {c c' : Cfg} (hc : CfgInv c) (hs : step c = some c') : CfgInv c' := by
  obtain ⟨q, l, h, r⟩ := c
  obtain ⟨hl, hok⟩ := hc
  dsimp only at hl hok
  have htl : s0 ∉ l.tail := fun hm => hl (List.mem_of_mem_tail hm)
  cases hok with
  | inr hlong =>
    cases q <;> cases h <;> simp only [step, table, Option.some.injEq] at hs
    · subst hs; exact ⟨by simp [hl], longOk_right (Or.inr ⟨rfl, Or.inl rfl⟩) hlong⟩
    · subst hs; exact ⟨by simp [hl], longOk_right (Or.inr ⟨rfl, Or.inr (Or.inl rfl)⟩) hlong⟩
    · subst hs; exact ⟨htl, Or.inr (longOk_cons hlong)⟩
    · subst hs; exact ⟨htl, Or.inr (longOk_cons hlong)⟩
    · subst hs; exact ⟨by simp [hl], longOk_right (Or.inl ⟨rfl, Or.inr rfl⟩) hlong⟩
    · subst hs; exact ⟨htl, Or.inr (longOk_cons hlong)⟩
    · subst hs; exact ⟨by simp [hl], longOk_right (Or.inl ⟨rfl, Or.inl rfl⟩) hlong⟩
    · subst hs; exact ⟨by simp [hl], longOk_right (Or.inr ⟨rfl, Or.inr (Or.inr rfl)⟩) hlong⟩
    · subst hs; exact ⟨htl, Or.inr (longOk_cons hlong)⟩
    · simp at hs
  | inl hshort =>
    match r with
    | [] =>
      cases q <;> cases h <;> simp [ShortOk] at hshort
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        refine ⟨htl, Or.inl ?_⟩
        cases l with
        | nil => simp at hshort
        | cons a t =>
          simp only [List.headD_cons] at hshort ⊢
          rcases hshort with rfl | rfl <;> simp [ShortOk]
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
    | [s1] =>
      cases q <;> cases h <;> simp [ShortOk] at hshort
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        refine ⟨htl, Or.inl ?_⟩
        cases l with
        | nil => simp [ShortOk]
        | cons a t =>
          simp only [List.headD_cons, List.tail_cons] at hshort ⊢
          cases a <;> simp [ShortOk] at hshort ⊢
          exact (hl (by simp)).elim
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨htl, Or.inl (by simp [ShortOk])⟩
    | [s1, s1] =>
      cases q <;> cases h <;> simp [ShortOk] at hshort
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨htl, Or.inr (by simp [LongOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨htl, Or.inr (by simp [LongOk])⟩
      · simp [step, table] at hs
    | [s0, s1] =>
      cases q <;> cases h <;> simp [ShortOk] at hshort
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨htl, Or.inr (by simp [LongOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨htl, Or.inr (by simp [LongOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
      · simp only [step, table, Option.some.injEq] at hs; subst hs
        exact ⟨by simp [hl], Or.inl (by simp [ShortOk])⟩
    | [s0] | [s2] | [s3] | [s4]
    | [s0, s0] | [s0, s2] | [s0, s3] | [s0, s4]
    | [s1, s0] | [s1, s2] | [s1, s3] | [s1, s4]
    | [s2, _] | [s3, _] | [s4, _]
    | _ :: _ :: _ :: _ =>
      simp [ShortOk] at hshort

private lemma inv_run (n : ℕ) : ∀ c : Cfg, run n = some c → CfgInv c := by
  induction n with
  | zero =>
    intro c hc
    simp only [run, Option.some.injEq] at hc
    subst hc
    exact ⟨by simp, Or.inl (by simp [ShortOk])⟩
  | succ n ih =>
    intro c hc
    rw [run] at hc
    cases hprev : run n with
    | none => simp [hprev] at hc
    | some c0 =>
      rw [hprev] at hc
      exact inv_step (ih c0 hprev) hc

theorem OMA.solution : OMA.R_bb25_peculiar_pattern_R1_H2_R1.H1 := by
  intro n l h
  have hinv := inv_run n ⟨B, l, s2, [s1, s1]⟩ h
  rcases hinv.2 with hshort | hlong
  · simp [ShortOk] at hshort
  · simp [LongOk] at hlong
