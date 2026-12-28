import OMAReductions.R_bb6_structured_overflow_R1

namespace OMA.P_bb6_structured_overflow_R1_H2

open OMA.S_bb6_structured_overflow

def Inv (c : Cfg) : Prop :=
  match c.q with
  | .E => c.r.headD false = true
  | .F =>
      (c.r.headD false = true ∧ c.r.tail.headD false = true) ∨
      (c.l.headD false = false ∧ c.r.headD false = true) ∨
      (c.l.headD false = false ∧ c.l.tail.headD false = false)
  | _ => True

private theorem inv_step {c c' : Cfg} (hc : Inv c) (hs : step c = some c') : Inv c' := by
  rcases c with ⟨q, l, h, r⟩
  cases q <;> cases h <;> simp only [step, table, Option.some.injEq] at hs
  · subst hs; trivial
  · cases hs
  · subst hs; trivial
  · subst hs; trivial
  · subst hs; trivial
  · subst hs; trivial
  · subst hs; simp [Inv]
  · subst hs; trivial
  · subst hs; trivial
  · subst hs
    simp only [Inv] at hc ⊢
    left; exact ⟨rfl, hc⟩
  · subst hs; trivial
  · subst hs
    simp only [Inv] at hc ⊢
    rcases hc with ⟨_, hr2⟩ | ⟨hl1, _⟩ | ⟨hl1, _⟩
    · right; left; exact ⟨rfl, hr2⟩
    · right; right; exact ⟨rfl, hl1⟩
    · right; right; exact ⟨rfl, hl1⟩

theorem inv_run (i : ℕ) : ∀ c, run i = some c → Inv c := by
  induction i with
  | zero =>
    intro c hc
    simp [run] at hc
    subst hc
    trivial
  | succ i ih =>
    intro c' hc'
    rw [run] at hc'
    cases h : run i with
    | none => rw [h] at hc'; simp at hc'
    | some c =>
      rw [h] at hc'
      exact inv_step (ih c h) hc'

end OMA.P_bb6_structured_overflow_R1_H2

theorem OMA.solution : OMA.R_bb6_structured_overflow_R1.H2 := by
  intro i l r hrun hr0
  have hinv := OMA.P_bb6_structured_overflow_R1_H2.inv_run i ⟨.F, l, true, r⟩ hrun
  simp only [OMA.P_bb6_structured_overflow_R1_H2.Inv] at hinv
  rcases hinv with ⟨h1, _⟩ | ⟨_, h1⟩ | h3
  · rw [hr0] at h1; contradiction
  · rw [hr0] at h1; contradiction
  · exact h3
