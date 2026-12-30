import OMAReductions.R_bb25_mixed_base_R1

section
open OMA.S_bb25_mixed_base
open State Symbol

private def InvH3 (c : Cfg) : Prop :=
  s0 ∉ c.r.tail ∧
  (s0 ∈ c.r → c.q = A ∧ c.h = s0) ∧
  (c.q = B → c.h = s4 → c.l.headD s0 = s0) ∧
  (c.q = A → c.h = s0 → c.r.headD s0 ≠ s4) ∧
  s4 ∉ c.l

private theorem headD_ne_of_not_mem {a : Symbol} {l : List Symbol}
    (h : a ∉ l) (ha : a ≠ s0) : l.headD s0 ≠ a := by
  cases l with
  | nil => exact ha.symm
  | cons x xs =>
    simp only [List.headD_cons]
    intro hx
    subst hx
    exact h (by simp)

private theorem invH3_step {c c' : Cfg} (hc : InvH3 c) (hs : step c = some c') : InvH3 c' := by
  rcases c with ⟨q, l, h, r⟩
  rcases hc with ⟨i1, i2, i3, i4, i5⟩
  have htl : ∀ {x : Symbol} {xs : List Symbol}, x ∉ xs → x ∉ xs.tail :=
    fun hx hm => hx (List.mem_of_mem_tail hm)
  have hno0 : s0 ∉ r →
      (r.headD s0 = s0 → r.tail.headD s0 ≠ s4) ∧ s0 ∉ r.tail ∧ s0 ∉ r.tail.tail := by
    intro hr
    cases r with
    | nil => simp
    | cons a t =>
      refine ⟨fun ha => ?_, htl hr, htl (htl hr)⟩
      simp only [List.headD_cons] at ha
      subst ha
      simp at hr
  cases q <;> cases h <;> simp only [step, table, Option.some.injEq, reduceCtorEq] at hs
  · -- A 0 : 1 R B
    cases hs
    exact ⟨htl i1, fun hm => absurd hm i1, fun _ h4 => absurd h4 (i4 rfl rfl), by simp, by simp [i5]⟩
  · -- A 1 : 2 L A
    cases hs
    have hr0 : s0 ∉ r := fun hm => by cases (i2 hm).2
    exact ⟨hr0, by simp [hr0], by simp, by simp, htl i5⟩
  · -- A 2 : 0 R B
    cases hs
    have hr0 : s0 ∉ r := fun hm => by cases (i2 hm).2
    exact ⟨htl (htl hr0), fun hm => absurd hm (htl hr0), by simp, by simp, by simp [i5]⟩
  · -- A 3 : 4 L B
    cases hs
    have hr0 : s0 ∉ r := fun hm => by cases (i2 hm).2
    have hl4 : l.headD s0 ≠ s4 := headD_ne_of_not_mem i5 (by simp)
    exact ⟨hr0, by simp [hr0], fun _ h4 => absurd h4 hl4, by simp, htl i5⟩
  · -- A 4 : 1 R A
    cases hs
    have hr0 : s0 ∉ r := fun hm => by cases (i2 hm).2
    have haux := hno0 hr0
    exact ⟨haux.2.2, fun hm => absurd hm haux.2.1, by simp, fun _ he => haux.1 he, by simp [i5]⟩
  · -- B 0 : 1 L A
    cases hs
    have hr0 : s0 ∉ r := fun hm => by cases (i2 hm).1
    exact ⟨hr0, by simp [hr0], by simp, by simp, htl i5⟩
  · -- B 1 : 3 R A
    cases hs
    have hr0 : s0 ∉ r := fun hm => by cases (i2 hm).1
    have haux := hno0 hr0
    exact ⟨haux.2.2, fun hm => absurd hm haux.2.1, by simp, fun _ he => haux.1 he, by simp [i5]⟩
  · -- B 2 : 1 R A
    cases hs
    have hr0 : s0 ∉ r := fun hm => by cases (i2 hm).1
    have haux := hno0 hr0
    exact ⟨haux.2.2, fun hm => absurd hm haux.2.1, by simp, fun _ he => haux.1 he, by simp [i5]⟩
  · -- B 4 : 0 L A
    cases hs
    have hr0 : s0 ∉ r := fun hm => by cases (i2 hm).1
    exact ⟨hr0, fun _ => ⟨rfl, i3 rfl rfl⟩, by simp, by simp, htl i5⟩

private theorem invH3_run (n : ℕ) {c : Cfg} (hr : run n = some c) : InvH3 c := by
  induction n generalizing c with
  | zero =>
    simp only [run, Option.some.injEq] at hr
    cases hr
    simp [InvH3]
  | succ n ih =>
    simp only [run, Option.bind_eq_some_iff] at hr
    obtain ⟨c0, h0, hs⟩ := hr
    exact invH3_step (ih h0) hs

theorem OMA.solution : OMA.R_bb25_mixed_base_R1.H3 := by
  intro n q l h r hr
  have ⟨hq, hh⟩ := (invH3_run n hr).2.1 (by simp)
  subst hq
  subst hh
  simp

end
