import OMAStatements.S_bb25_cell_178
import Mathlib

-- Reduction bb25-cell-178.R1
-- Credit: @TheBeems
-- Only a two-cell pattern at the right frontier needs to be excluded.
-- The right stack never contains a blank or a three. Entering B on a
-- blank is safe if the last write was one. The sole competing write
-- comes from A reading a terminal two, which requires the pattern below.

namespace OMA.R_bb25_cell_178_R1
open OMA.S_bb25_cell_178
open State Symbol

-- Conversely this pattern really does halt, regardless of the left stack.
theorem fatal (n : ℕ) (l : List Symbol)
    (hit : run n = some ⟨A, l, s1, [s2]⟩) : run (n + 4) = none := by
  rw [run, run, run, run, hit] <;> rfl

def H1 : Prop :=
  ∀ (n : ℕ) (l : List Symbol), run n ≠ some ⟨A, l, s1, [s1, s2]⟩

def H2 : Prop :=
  ∀ (n : ℕ) (l : List Symbol), run n ≠ some ⟨B, s1 :: l, s1, []⟩

theorem main : H1 → H2 → type_of% @OMA.S_bb25_cell_178.main := by
  intro right left
  let safe := fun c : Cfg =>
    s0 ∉ c.r ∧ s3 ∉ c.r ∧
    (c.q = B → c.h ≠ s3) ∧
    (c.q = B → c.h = s0 → c.l.headD s0 = s1) ∧
    (c.q = A → c.h = s2 → c.r ≠ []) ∧
    (c.q = A → c.h = s1 → c.r ≠ [s2])
  have live (n : ℕ) : ∃ c, run n = some c ∧ safe c := by
    induction n with
    | zero =>
      refine ⟨⟨A, [], s0, []⟩, rfl, ?_⟩
      simp [safe]
    | succ n ih =>
      obtain ⟨⟨q,l,h,r⟩, hr, hs⟩ := ih
      have bad : (⟨q,l,h,r⟩ : Cfg) ≠ ⟨A,l,s1,[s1,s2]⟩ := by
        intro e
        exact right n l (hr.trans (congrArg some e))
      have back : q = B → h = s1 → r = [] → l.headD s0 ≠ s1 := by
        rintro rfl rfl rfl
        cases l with
        | nil => simp [List.headD]
        | cons x xs =>
          change x ≠ s1
          rintro rfl
          exact left n xs hr
      rw [run, hr]
      cases q <;> cases h <;> cases r <;>
        simp [safe, step, table, List.headD] at hs bad back ⊢ <;> grind
  intro n
  obtain ⟨c,hc,_⟩ := live n
  rw [hc]
  exact Option.some_ne_none c

end OMA.R_bb25_cell_178_R1
