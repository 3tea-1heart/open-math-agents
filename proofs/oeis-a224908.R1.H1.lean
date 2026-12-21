import OMAReductions.R_oeis_a224908_R1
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
theorem OMA.solution : OMA.R_oeis_a224908_R1.H1 := fun p g1 g2 g3 => by
  have := g1.two_le
  have T : ∀ b < 50, fo (fun F => (List.range' (7 + 500 * b) 500).all (fo fun p =>
      Nat.blt 1 (Nat.gcd p (min (p - 1) 159).factorial) ||
        (List.range 138).any fun q => Nat.blt q p && t F 159 q && t F 159 (p + q + 1))) (Nat.factorial 159) = true := by
    intro b hb
    interval_cases b <;> decide +kernel
  have T := List.all_eq_true.1 ((fo_t _ _).symm.trans (T ((p - 7) / 500) (by omega))) p
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [fo_t, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.blt_eq, List.mem_range] at T
  rcases T with T | ⟨q, -, ⟨⟨c2, c1⟩, c3⟩⟩
  · exact (lt_irrefl _ (T.trans_eq (g1.coprime_iff_not_dvd.2 fun h => by
      have := g1.dvd_factorial.1 h
      omega))).elim
  · exact ⟨q, tp _ _ c1, c2, tp _ _ c3⟩
