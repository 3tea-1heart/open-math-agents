import OMAStatements.S_bb25_two_mode_2x_5_3
import Mathlib.Tactic

-- The A-block and single direct-return calculations are due to
-- @SirMacke and @perturbedmuffin in the problem discussion.
namespace OMA.R_bb25_two_mode_2x_5_3_R1
open OMA.S_bb25_two_mode_2x_5_3

-- Only B entries following a reset, with the preimages for any number
-- of consecutive direct returns at the same height combined.
def H1 : Prop :=
  ∀ n q v k r p : ℕ, run n = some (.B (3*q+1) v) →
    (v = 0 ∨ v = 2) → (p = 9 ∨ p = 11) →
    8 * 2^k ≤ 5*q+v+10+k →
    10*q+2*v+15 + 3^r*(3*k+p) ≠ 32 * 2^k+k

-- A change of height at the start of the direct returns.
def H2 : Prop :=
  ∀ k r p q : ℕ, 0 < k → (p = 9 ∨ p = 11) → q ≤ k →
    3^r*(3*k+p) ≠ 16 * 2^k+k+5+2*q

theorem height (n : ℕ) : ∀ x y, run n = some (.A x y) →
    ∃ h : ℕ, x+4 = 8 * 2^h := by
  induction n with
  | zero =>
    intro x y e
    simp [run] at e
    exact ⟨0, by omega⟩
  | succ n ih =>
    intro x y e
    rw [run] at e
    cases a : run n with
    | none => simp [a] at e
    | some s =>
      rw [a] at e
      change step s = _ at e
      cases s with
      | A u v =>
        obtain ⟨h, hh⟩ := ih u v a
        refine ⟨h+1, ?_⟩
        rw [pow_succ]
        simp only [step] at e
        split_ifs at e <;> simp at e
        omega
      | B u v =>
        refine ⟨0, ?_⟩
        simp only [step] at e
        split_ifs at e <;> simp at e ⊢
        omega

theorem jump (gap : H2) (h k q r p : ℕ) (hp : p = 9 ∨ p = 11)
    (cap : 3*q+5 ≤ 8*2^h)
    (lo : 8 * 2^k + q ≤ 16 * 2^h + k)
    (eq : 32 * 2^h + 3^r*(3*k+p) = 32 * 2^k+k+2*q+5) :
    h = k ∧ 3^r*(3*k+p) = k+2*q+5 := by
  have hk : k < 2^k := Nat.lt_pow_self (by decide)
  rcases lt_trichotomy h k with a | a | a
  · by_cases b : h+1 = k
    · have he : 2^k = 2^h * 2 := by rw [← b, pow_succ]
      exact (gap k r p q (by omega) hp (by omega) (by omega)).elim
    have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show h+2 ≤ k by omega)
    rw [pow_succ, pow_succ] at he
    omega
  · subst k
    exact ⟨rfl, by omega⟩
  · have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show k+1 ≤ h by omega)
    rw [pow_succ] at he
    omega

theorem startSafe (k r p : ℕ) (hp : p = 9 ∨ p = 11)
    (lo : 8 * 2^k ≤ 12+k) (eq : 19 + 3^r*(3*k+p) = 32 * 2^k+k) : False := by
  have hk : k < 2^k := Nat.lt_pow_self (by decide)
  have hz : k = 0 := by
    by_contra a
    have he := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ k by omega)
    norm_num at he
    omega
  subst k
  rcases hp with rfl|rfl <;> norm_num at eq <;> omega

-- Trace a forbidden entrance back through either a reset or a direct return.
set_option maxHeartbeats 1000000 in
theorem back (reset : H1) (gap : H2) (n q v k r p : ℕ)
    (ih : ∀ m, m < n → ∀ x y h j s t : ℕ, run m = some (.A x y) →
      x+4 = 8*2^h → h ≤ j → (t = 9 ∨ t = 11) →
      8*2^j+h ≤ x+y+4+j →
      2*(x+y)+3^s*(3*j+t)+3 = 32*2^j+j+2*h → False)
    (e : run n = some (.B (3*q+1) v))
    (hp : p = 9 ∨ p = 11) (lo : 8*2^k ≤ 5*q+v+10+k)
    (eq : 10*q+2*v+15+3^r*(3*k+p) = 32*2^k+k) : False := by
  cases n with
  | zero => simp [run] at e
  | succ m =>
    rw [run] at e
    cases a : run m with
    | none => simp [a] at e
    | some z =>
      rw [a] at e
      change step z = _ at e
      cases z with
      | B x y =>
        apply reset (m+1) q v k r p _ _ hp lo eq
        · rw [run, a]
          exact e
        · simp only [step] at e
          split_ifs at e <;> simp at e <;> omega
      | A x y =>
        obtain ⟨h, hh⟩ := height m x y a
        by_cases exc : y = x+2
        · apply ih m (by omega) x y h h 0 9 a hh le_rfl (.inl rfl) (by omega)
          rw [pow_zero, one_mul]
          omega
        have orig : x = y+3*q+1 ∧ v = 2*y := by
          simp only [step] at e
          split_ifs at e <;> simp at e
          omega
        obtain ⟨rfl, val⟩ := jump gap h k q r p hp (by omega) (by omega) (by omega)
        apply ih m (by omega) x y h h (r+1) p a hh le_rfl hp (by omega)
        rw [pow_succ, mul_right_comm (3^r) 3 (3*h+p)]
        omega

set_option maxHeartbeats 1000000 in
theorem avoid (reset : H1) (gap : H2) (n : ℕ) :
    ∀ x y h k r p : ℕ, run n = some (.A x y) →
      x+4 = 8*2^h → h ≤ k → (p = 9 ∨ p = 11) →
      8*2^k+h ≤ x+y+4+k →
      2*(x+y)+3^r*(3*k+p)+3 = 32*2^k+k+2*h → False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x y h k r p e hh hk hp lo eq
    cases n with
    | zero =>
      simp [run] at e
      apply startSafe k r p hp (by omega)
      have hz : h = 0 := by
        have hlt : h < 2^h := Nat.lt_pow_self (by decide)
        omega
      omega
    | succ n =>
      rw [run] at e
      cases a : run n with
      | none => simp [a] at e
      | some s =>
        rw [a] at e
        change step s = _ at e
        cases s with
        | A u v =>
          have ex : x = 2*u+4 ∧ y+u+3 = v := by
            simp only [step] at e
            split_ifs at e <;> simp at e
            omega
          cases h with
          | zero =>
            obtain ⟨b, hb⟩ := height n u v a
            have hb0 : b < 2^b := Nat.lt_pow_self (by decide)
            norm_num at hh
            omega
          | succ l =>
            rw [pow_succ] at hh
            exact ih n (by omega) u v l k r p a (by omega) (by omega) hp (by omega) (by omega)
        | B u v =>
          have ex : x = 4 ∧ u = 3*(u/3)+1 ∧ y = 5*(u/3)+v+2 := by
            simp only [step] at e
            split_ifs at e <;> simp at e
            omega
          have hz : h = 0 := by
            have hlt : h < 2^h := Nat.lt_pow_self (by decide)
            omega
          apply back reset gap n (u/3) v k r p (fun m hm => ih m (by omega)) _ hp (by omega) (by omega)
          rw [← ex.2.1]
          exact a

theorem main : H1 → H2 → type_of% @OMA.S_bb25_two_mode_2x_5_3.main := by
  intro reset gap n
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    cases e : run n with
    | none => exact (ih e).elim
    | some s =>
      change step s ≠ none
      cases s with
      | B x y => simp only [step]; split_ifs <;> simp
      | A x y =>
        obtain ⟨h, hh⟩ := height n x y e
        have safe : y ≠ x+1 := by
          intro stop
          apply avoid reset gap n x y h h 0 11 e hh le_rfl (.inr rfl) (by omega)
          rw [pow_zero, one_mul]
          omega
        simp only [step, safe, if_false]
        split_ifs <;> simp

end OMA.R_bb25_two_mode_2x_5_3_R1
