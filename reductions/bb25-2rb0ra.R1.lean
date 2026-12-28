import OMAStatements.S_bb25_2rb0ra
import Mathlib

-- Reduction bb25-2rb0ra.R1
-- Credit: @TheBeems
-- A left move can never expose a 4. On the right we maintain separation
-- of the 4s, so the B4 instruction cannot deliver a 4 to state A either.

namespace OMA.R_bb25_2rb0ra_R1
open OMA.S_bb25_2rb0ra
open Symbol State

/-- Exclude a rightward A1 crossing into a 4. -/
def H1 : Prop :=
  ∀ n l r, run n = some ⟨A, l, s1, r⟩ → r.headD s0 ≠ s4

/-- Exclude an A3 rewrite immediately to the left of a 4. -/
def H2 : Prop :=
  ∀ n l r, run n = some ⟨A, l, s3, r⟩ → r.headD s0 ≠ s4

theorem main : H1 → H2 → type_of% @OMA.S_bb25_2rb0ra.main := by
  intro one three
  let sep (r : List Symbol) := ∀ i : ℕ, r[i]? = some s4 → r[i+1]? ≠ some s4
  have push (h : Symbol) (r : List Symbol) :
      sep (h :: r) ↔ (h = s4 → r.headD s0 ≠ s4) ∧ sep r := by
    constructor
    · intro hs
      constructor
      · intro he
        have a := hs 0 (by simp [he])
        cases r <;> simpa [List.headD] using a
      · intro i
        simpa using hs (i+1)
    · rintro ⟨first, rest⟩ i
      cases i with
      | zero => cases r <;> simpa [List.headD] using first
      | succ i => simpa using rest i
  let good (c : Cfg) := s4 ∉ c.l ∧ sep (c.h :: c.r) ∧ (c.q = A → c.h ≠ s4)
  have inv (n : ℕ) : ∃ c, run n = some c ∧ good c := by
    induction n with
    | zero =>
      refine ⟨⟨A, [], s0, []⟩, rfl, ?_⟩
      simp [good, push, show sep [] by intro i; simp]
    | succ n ih =>
      obtain ⟨⟨q, l, h, r⟩, eq, clean, separated, live⟩ := ih
      change s4 ∉ l at clean
      change sep (h :: r) at separated
      change q = A → h ≠ s4 at live
      obtain ⟨edge, tail⟩ := (push h r).mp separated
      rw [run, eq]
      change ∃ c, step ⟨q, l, h, r⟩ = some c ∧ good c
      have right (b : Symbol) (p : State) (instr : table q h = some (b, true, p))
          (hb : b ≠ s4) (hp : p = A → r.headD s0 ≠ s4) :
          ∃ c, step ⟨q, l, h, r⟩ = some c ∧ good c := by
        refine ⟨⟨p, b :: l, r.headD s0, r.tail⟩, by simp [step, instr], ?_, ?_, hp⟩
        · change s4 ∉ b :: l
          simp [Ne.symm hb, clean]
        · change sep (r.headD s0 :: r.tail)
          cases r with
          | nil => exact (push s0 []).mpr ⟨by simp, tail⟩
          | cons x xs => exact tail
      have left (b : Symbol) (p : State) (instr : table q h = some (b, false, p))
          (hb : b = s4 → r.headD s0 ≠ s4) :
          ∃ c, step ⟨q, l, h, r⟩ = some c ∧ good c := by
        have hl : l.headD s0 ≠ s4 := by
          intro e
          apply clean
          cases l with
          | nil => simp [List.headD] at e
          | cons x xs => exact List.mem_cons.mpr (Or.inl e.symm)
        refine ⟨⟨p, l.tail, l.headD s0, b :: r⟩, by simp [step, instr], ?_, ?_, fun _ => hl⟩
        · change s4 ∉ l.tail
          cases l with
          | nil => exact clean
          | cons x xs => exact fun ht => clean (List.mem_cons_of_mem _ ht)
        · exact (push _ _).mpr ⟨fun e => (hl e).elim, (push _ _).mpr ⟨hb, tail⟩⟩
      cases q <;> cases h
      · exact right s1 B rfl (by simp) (by simp)
      · exact right s2 A rfl (by simp) (fun _ => one n l r eq)
      · exact left s3 B rfl (by simp)
      · exact left s4 A rfl (fun _ => three n l r eq)
      · exact (live rfl rfl).elim
      · exact left s2 A rfl (by simp)
      · exact right s0 B rfl (by simp) (by simp)
      · exact left s1 A rfl (by simp)
      · exact right s2 B rfl (by simp) (by simp)
      · exact right s0 A rfl (by simp) (fun _ => edge rfl)
  intro n
  obtain ⟨c, hc, _⟩ := inv n
  simp [hc]

end OMA.R_bb25_2rb0ra_R1
