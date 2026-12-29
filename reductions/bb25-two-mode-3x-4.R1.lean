import OMAStatements.S_bb25_two_mode_3x_4
import Mathlib

namespace OMA.R_bb25_two_mode_3x_4_R1

open OMA.S_bb25_two_mode_3x_4

-- Every A block begins with first counter 6.
private theorem shape (n : ℕ) : ∀ a b, run n = some (.A a b) →
    ∃ l : ℕ, a + 2 = 8 * 3^l := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    intro a b h
    rw [run] at h
    cases e : run n with
    | none => simp [e] at h
    | some m =>
      rw [e] at h
      change step m = _ at h
      cases m with
      | A x y =>
        obtain ⟨l, hl⟩ := ih x y e
        refine ⟨l+1, ?_⟩
        rw [pow_succ]
        simp only [step] at h
        split_ifs at h <;> simp at h <;> omega
      | B x y =>
        refine ⟨0, ?_⟩
        rw [pow_zero]
        simp only [step] at h
        split_ifs at h <;> simp at h <;> omega

-- For a direct return from A to B(3q,b), the two exponents must agree.
private theorem align (q b j l : ℕ)
    (stop : 7*q + b + j + 7 = 24 * 3^j)
    (origin : 9*q + b + 5 = 24 * 3^l ∨ 9*q + b + 4 = 24 * 3^l) :
    2*q = j+2 ∨ 2*q = j+3 := by
  have hj : j < 3^j := Nat.lt_pow_self (by decide)
  have hj' : 0 < 3^j := by positivity
  rcases lt_trichotomy j l with lt | eq | gt
  · have h := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show j+1 ≤ l from lt)
    rw [pow_succ] at h
    omega
  · subst l
    omega
  · have h := Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) (show l+1 ≤ j from gt)
    rw [pow_succ] at h
    omega

private theorem origin (n q b : ℕ) (h : run n = some (.B (3*q) b)) :
    b = 5 ∨ b = 7 ∨ ∃ l : ℕ, 9*q + b + 5 = 24 * 3^l ∨ 9*q + b + 4 = 24 * 3^l := by
  cases n with
  | zero => simp [run] at h; omega
  | succ n =>
    rw [run] at h
    cases e : run n with
    | none => simp [e] at h
    | some m =>
      rw [e] at h
      change step m = _ at h
      cases m with
      | B x y =>
        simp only [step] at h
        split_ifs at h <;> simp at h <;> omega
      | A x y =>
        obtain ⟨l, hl⟩ := shape n x y e
        right; right
        refine ⟨l, ?_⟩
        simp only [step] at h
        split_ifs at h <;> simp at h <;> omega

-- Separate the fixed second counters from direct returns with a
-- first counter determined by the length of the final A block.
def H1 : Prop := ∀ n q b j : ℕ, run n = some (.B (3*q) b) →
    (b = 5 ∨ b = 7) → 7*q + b + j + 7 ≠ 24 * 3^j

def H2 : Prop := ∀ n q b j : ℕ, run n = some (.B (3*q) b) →
    (2*q = j+2 ∨ 2*q = j+3) → 7*q + b + j + 7 ≠ 24 * 3^j

theorem main : H1 → H2 → type_of% @OMA.S_bb25_two_mode_3x_4.main := by
  intro fixed direct
  have avoid (n : ℕ) : ∀ a b, run n = some (.A a b) →
      ∀ j : ℕ, a+b+j+5 ≠ 3*(a+2)*3^j := by
    induction n with
    | zero => simp [run]
    | succ n ih =>
      intro a b h j bad
      rw [run] at h
      cases e : run n with
      | none => simp [e] at h
      | some m =>
        rw [e] at h
        change step m = _ at h
        cases m with
        | A x y =>
          apply ih x y e (j+1)
          simp only [step] at h
          split_ifs at h <;> simp only [Option.some.injEq, Mode.A.injEq, reduceCtorEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [pow_succ, show 3*(x+2)*(3^j*3) = 3*(3*x+4+2)*3^j by ring]
          omega
        | B x y =>
          by_cases hx : x % 3 = 0
          · simp only [step, hx, if_true, Option.some.injEq, Mode.A.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hj : j < 3^j := Nat.lt_pow_self (by decide)
            change 6 + (7*(x/3)+y-4) + j + 5 = 24 * 3^j at bad
            have eq : 7*(x/3) + y + j + 7 = 24 * 3^j := by omega
            have ex : run n = some (.B (3*(x/3)) y) := by
              rw [show 3*(x/3) = x by omega]
              exact e
            rcases origin n (x/3) y ex with hy | hy | ⟨l,hl⟩
            · exact fixed n _ y j ex (.inl hy) eq
            · exact fixed n _ y j ex (.inr hy) eq
            · exact direct n _ y j ex (align _ _ _ _ eq hl) eq
          · simp only [step] at h
            split_ifs at h <;> simp at h <;> omega
  intro n
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    cases e : run n with
    | none => exact (ih e).elim
    | some m =>
      change step m ≠ none
      cases m with
      | A a b =>
        have ha := avoid n a b e 0
        simp only [pow_zero, mul_one] at ha
        simp only [step]
        split_ifs <;> simp <;> omega
      | B a b =>
        simp only [step]
        split_ifs <;> simp

end OMA.R_bb25_two_mode_3x_4_R1
