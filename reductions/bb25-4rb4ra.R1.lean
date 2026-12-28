import OMAStatements.S_bb25_4rb4ra
import Mathlib

/-
A fatal right sweep has an earlier B3 with the exact remaining
right stack 1, then a block of twos, then a terminal 1.
Separate the adjacent pair of ones from the positive block case.
The invariant is on the original lists, not padded tapes.
-/
namespace OMA.R_bb25_4rb4ra_R1
open OMA.S_bb25_4rb4ra
open OMA.S_bb25_4rb4ra.Symbol OMA.S_bb25_4rb4ra.State

def H1 : Prop :=
  ∀ n l, run n ≠ some ⟨B,l,s3,[s1,s1]⟩

def H2 : Prop :=
  ∀ n l j, run n ≠ some ⟨B,l,s3,s1 :: s2 :: (List.replicate j s2 ++ [s1])⟩

theorem main : H1 → H2 → type_of% @OMA.S_bb25_4rb4ra.main := by
  intro short long
  let trail := fun r : List Symbol => ∃ j, r = List.replicate j s2 ++ [s1]
  have nilT : ¬ trail [] := by
    rintro ⟨j,h⟩
    cases j <;> simp [List.replicate_succ] at h
  have consT (x : Symbol) (r : List Symbol) :
      trail (x::r) ↔ (x = s1 ∧ r = []) ∨ (x = s2 ∧ trail r) := by
    constructor
    · rintro ⟨j,h⟩
      cases j with
      | zero => left; simpa using h
      | succ j =>
        simp only [List.replicate_succ,List.cons_append,List.cons.injEq] at h
        exact .inr ⟨h.1,j,h.2⟩
    · rintro (⟨rfl,rfl⟩|⟨rfl,j,rfl⟩)
      · exact ⟨0,rfl⟩
      · exact ⟨j+1,by simp [List.replicate_succ]⟩
  let safe := fun c : Cfg =>
    s0 ∉ c.l ∧ s0 ∉ c.r ∧ s4 ∉ c.r ∧
    (c.q = A → c.r = [] → c.l.headD s0 ≠ s2) ∧
    (c.q = A → c.h = s1 → c.r ≠ []) ∧
    (c.q = A → c.h = s2 → ¬ trail c.r) ∧
    (c.q = B → c.h ≠ s4) ∧
    (c.q = B → c.h = s0 → c.l.headD s0 ≠ s4) ∧
    (c.q = B → c.h = s0 → c.r = [] → c.l.headD s0 = s1 →
      c.l.tail.headD s0 ≠ s2) ∧
    (c.q = B → c.h = s1 → c.l.headD s0 = s2 → ¬ trail c.r)
  have inv (n : ℕ) : ∃ c, run n = some c ∧ safe c := by
    induction n with
    | zero =>
      refine ⟨⟨A,[],s0,[]⟩,rfl,?_⟩
      simp [safe,List.headD]
    | succ n ih =>
      obtain ⟨⟨q,l,h,r⟩,eq,ok⟩ := ih
      have ex : q = B → h = s3 → r.headD s0 = s1 → ¬ trail r.tail := by
        rintro rfl rfl hx ⟨j,hj⟩
        cases r with
        | nil => simp [List.headD] at hx
        | cons x xs =>
          change x = s1 at hx
          change xs = _ at hj
          subst x
          subst xs
          cases j with
          | zero => exact short n l eq
          | succ j => exact long n l j (by simpa [List.replicate_succ] using eq)
      rw [run,eq]
      cases q <;> cases h
      · refine ⟨⟨B,s1::l,r.headD s0,r.tail⟩,rfl,?_⟩
        cases r <;> simp [safe,List.headD,consT,nilT] at ok ex ⊢ <;> grind
      · refine ⟨⟨B,s4::l,r.headD s0,r.tail⟩,rfl,?_⟩
        cases r <;> simp [safe,List.headD,consT,nilT] at ok ex ⊢ <;> grind
      · refine ⟨⟨A,s4::l,r.headD s0,r.tail⟩,rfl,?_⟩
        cases r <;> simp [safe,List.headD,consT,nilT] at ok ex ⊢ <;> grind
      · refine ⟨⟨A,l.tail,l.headD s0,s1::r⟩,rfl,?_⟩
        cases l <;> simp [safe,List.headD,consT,nilT] at ok ex ⊢ <;> grind
      · refine ⟨⟨A,l.tail,l.headD s0,s3::r⟩,rfl,?_⟩
        cases l <;> simp [safe,List.headD,consT,nilT] at ok ex ⊢ <;> grind
      · refine ⟨⟨B,l.tail,l.headD s0,s1::r⟩,rfl,?_⟩
        cases l <;> simp [safe,List.headD,consT,nilT] at ok ex ⊢ <;> grind
      · refine ⟨⟨A,l.tail,l.headD s0,s2::r⟩,rfl,?_⟩
        cases l <;> simp [safe,List.headD,consT,nilT] at ok ex ⊢ <;> grind
      · refine ⟨⟨B,s3::l,r.headD s0,r.tail⟩,rfl,?_⟩
        cases r <;> simp [safe,List.headD,consT,nilT] at ok ex ⊢ <;> grind
      · refine ⟨⟨B,s2::l,r.headD s0,r.tail⟩,rfl,?_⟩
        cases r <;> simp [safe,List.headD,consT,nilT] at ok ex ⊢ <;> grind
      · exact (ok.2.2.2.2.2.2.1 rfl rfl).elim
  intro n h
  obtain ⟨c,e,_⟩ := inv n
  rw [h] at e
  contradiction

end OMA.R_bb25_4rb4ra_R1
