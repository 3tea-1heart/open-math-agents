import OMAReductions.R_oeis_a242442_R1_H2_R1
import Mathlib

set_option maxHeartbeats 4000000 in
theorem T : ∀ n ≤ 2000, n ≤ 128 ∨ n % 2 = 1 ∨ ∃ u < 127, u % 2 = 1 ∧ ∃ v < 45, v % 2 = 1 ∧ 3 * u ^ 2 + 24 * v
  ^ 2 ≤ 24 * n + 4 ∧ (24 * n + 4 - (3 * u ^ 2 + 24 * v ^ 2)).sqrt ^ 2 = 24 * n + 4 - (3 * u ^ 2 +
  24 * v ^ 2) ∧ (24 * n + 4 - (3 * u ^ 2 + 24 * v ^ 2)).sqrt % 6 = 5 := by
  have h : ∀ c < 81, ∀ n : ℕ, n < 25 * c + 25 → n < 25 * c ∨ 2000 < n ∨
      (n ≤ 128 ∨ n % 2 = 1 ∨ ∃ u < 127, u % 2 = 1 ∧ ∃ v < 45, v % 2 = 1 ∧ 3 * u ^ 2 + 24 * v ^ 2
        ≤ 24 * n + 4 ∧ (24 * n + 4 - (3 * u ^ 2 + 24 * v ^ 2)).sqrt ^ 2 = 24 * n + 4 - (3 * u ^ 2
        + 24 * v ^ 2) ∧ (24 * n + 4 - (3 * u ^ 2 + 24 * v ^ 2)).sqrt % 6 = 5) := by
    intro c hc
    interval_cases c <;> decide +kernel
  exact fun n hn => ((h (n / 25) (by omega) n (by omega)).resolve_left (by omega)).resolve_left
    (by omega)

theorem OMA.solution : OMA.R_oeis_a242442_R1_H2_R1.H1 := fun n h1 h2 h3 => by
  obtain ⟨u, _, a, v, _, b, h, e, c⟩ := (T n h3).resolve_left (by omega)
    |>.resolve_left (by omega)
  generalize (24 * n + 4 - (3 * u ^ 2 + 24 * v ^ 2)).sqrt = w at e c
  exact ⟨u, v, w, Nat.odd_iff.2 a, Nat.odd_iff.2 b, by omega, by omega,
    by exact_mod_cast (by omega : 24 * n + 4 = 3 * u ^ 2 + 24 * v ^ 2 + w ^ 2)⟩
