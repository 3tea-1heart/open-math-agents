import OMAReductions.R_oeis_a159704_R1_H2_R1
import Mathlib

def t (F B : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => Nat.blt 0 k && Nat.blt k.succ ((B + 1) ^ 2) &&
    Nat.beq (Nat.gcd k.succ (bif Nat.blt k B then k.factorial else F)) 1

theorem tp (B m : ℕ) (h : t B.factorial B m = true) : m.Prime := by
  cases m with
  | zero => exact absurd h (by simp [t])
  | succ k =>
    simp only [t, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.succ_eq_add_one] at h
    obtain ⟨⟨h1, h2⟩, g⟩ := h
    have := Nat.sqrt_lt'.2 h2
    have := Nat.sqrt_lt_self (show 1 < k + 1 by omega)
    refine Nat.prime_def_le_sqrt.2 ⟨by omega, fun d d2 hd hdv => ?_⟩
    have e : ∃ j, d ≤ j ∧ Nat.gcd (k + 1) j.factorial = 1 := by
      cases q : Nat.blt k B <;> rw [q] at g
      · exact ⟨B, by omega, g⟩
      · exact ⟨k, by omega, g⟩
    obtain ⟨j, hj, g⟩ := e
    have := Nat.dvd_gcd hdv (Nat.dvd_factorial (by omega) hj)
    rw [g, Nat.dvd_one] at this
    omega

def fo (f : ℕ → Bool) : ℕ → Bool
  | 0 => f 0
  | k + 1 => f k.succ

theorem fo_t (f : ℕ → Bool) (x : ℕ) : fo f x = f x := by cases x <;> rfl

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a159704_R1_H2_R1.H1 := fun m g1 g2 g3 g4 => by
  have T : ∀ b < 29, fo (fun F => (List.range' (5572 + 500 * b) 500).all (fo fun m =>
      m % 3 != 1 ||
        Nat.ble 3 (2 * m % 5) ||
        (List.range 3320).any fun p => Nat.ble p (2 * m) && Nat.blt p (2 * m - p) && (Nat.beq (p % 30) 7 || (Nat.beq (p % 30) 13 || Nat.beq (p % 30) 19)) && (Nat.beq ((2 * m - p) % 30) 7 || (Nat.beq ((2 * m - p) % 30) 13 || Nat.beq ((2 * m - p) % 30) 19)) && p % 30 != (2 * m - p) % 30 && t F 201 p && t F 201 (p + 4) && t F 201 (2 * m - p) && t F 201 (2 * m - p + 4))) (Nat.factorial 201) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((m - 5572) / 500) (by omega))) m
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, bne_iff_ne, List.mem_range] at T
  rcases T with (T | T) | ⟨p, -, ⟨⟨⟨⟨⟨⟨⟨⟨s1, c1⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩⟩
  · omega
  · omega
  · exact ⟨p, 2 * m - p, c1, by omega, c3, c4, c5, tp _ _ c6, tp _ _ c7, tp _ _ c8, tp _ _ c9⟩
