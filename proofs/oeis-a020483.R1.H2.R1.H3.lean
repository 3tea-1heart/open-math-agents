import OMAReductions.R_oeis_a020483_R1_H2_R1

namespace OMA.Sol_oeis_a020483_R1_H2_R1_H3

theorem wt {n : ℕ} (p : ℕ) (h : p.Prime ∧ (p + 2 * n).Prime := by norm_num) : ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := ⟨p, h⟩

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 8000000 in
section
theorem C4001 : ∀ n : ℕ, 4001 ≤ n → n ≤ 4500 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 23, wt 41, wt 19, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 31, wt 13,
    wt 11, wt 37, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 29, wt 7, wt 5, wt 3, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 3, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 59, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3,
    wt 97, wt 23, wt 41, wt 19, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 73, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 5, wt 3, wt 61, wt 7, wt 5, wt 3, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 19, wt 17, wt 37, wt 13, wt 11, wt 19,
    wt 7, wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3,
    wt 31, wt 19, wt 17, wt 43, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7,
    wt 5, wt 3, wt 5, wt 3, wt 3, wt 5, wt 3, wt 67, wt 13, wt 11, wt 61, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 43,
    wt 7, wt 5, wt 3, wt 41, wt 23, wt 31, wt 19, wt 17, wt 31, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 31, wt 29, wt 31, wt 29, wt 23, wt 31, wt 19,
    wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3,
    wt 5, wt 3, wt 67, wt 13, wt 11, wt 61, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 47, wt 53, wt 31, wt 29, wt 47, wt 37, wt 23, wt 41,
    wt 19, wt 17, wt 41, wt 13, wt 11, wt 29, wt 7, wt 5, wt 3, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 31, wt 19, wt 17, wt 61, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3,
    wt 11, wt 17, wt 7, wt 5, wt 3, wt 37, wt 7, wt 5, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 23,
    wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13,
    wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 43, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11,
    wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 19,
    wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 37, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3,
    wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 11, wt 23,
    wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 67, wt 19, wt 17, wt 61, wt 13, wt 11, wt 73, wt 7,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 31, wt 29, wt 37, wt 31, wt 23, wt 31, wt 19, wt 17, wt 43, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 29, wt 7, wt 5, wt 3, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 3, wt 29, wt 29, wt 37, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 7]
theorem C4501 : ∀ n : ℕ, 4501 ≤ n → n ≤ 5000 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 5, wt 3, wt 5, wt 3, wt 3, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3,
    wt 7, wt 5, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 79, wt 7, wt 5, wt 3, wt 37, wt 23, wt 67, wt 19, wt 17, wt 61, wt 13, wt 11,
    wt 79, wt 7, wt 5, wt 3, wt 13, wt 11, wt 43, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 17, wt 61, wt 13, wt 11, wt 19, wt 7,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 37, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13,
    wt 11, wt 17, wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 13, wt 11, wt 29, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 17,
    wt 41, wt 13, wt 11, wt 29, wt 7, wt 5, wt 3, wt 37, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3,
    wt 11, wt 53, wt 7, wt 5, wt 3, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 23, wt 41, wt 19, wt 17, wt 41, wt 13, wt 11,
    wt 29, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 37, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3,
    wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 3, wt 23, wt 23,
    wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11,
    wt 29, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 37, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 89, wt 7, wt 5, wt 3, wt 13,
    wt 11, wt 23, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 37, wt 61, wt 47, wt 31, wt 29, wt 41,
    wt 61, wt 23, wt 47, wt 19, wt 17, wt 29, wt 13, wt 11, wt 23, wt 7, wt 5, wt 3, wt 37, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 13,
    wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 43, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 17,
    wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 13,
    wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7,
    wt 5, wt 3, wt 3, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3,
    wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 11,
    wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 61, wt 7, wt 5, wt 3, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3,
    wt 5, wt 3, wt 37, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 67, wt 7, wt 5, wt 3, wt 19, wt 17, wt 109, wt 13, wt 11, wt 79, wt 7,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 37, wt 137, wt 31, wt 29, wt 29, wt 79, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7]
theorem C5001 : ∀ n : ℕ, 5001 ≤ n → n ≤ 5500 → ∃ p : ℕ, p.Prime ∧ (p + 2 * n).Prime := by
  intro n h1 h2
  interval_cases n
  exacts [wt 5, wt 3, wt 3, wt 29, wt 29, wt 67, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 23, wt 29,
    wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 11, wt 23, wt 7, wt 5, wt 3, wt 13, wt 11,
    wt 11, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 23, wt 29, wt 19, wt 17, wt 23, wt 13,
    wt 11, wt 17, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 13, wt 11, wt 59, wt 7, wt 5, wt 3, wt 19, wt 17, wt 47, wt 13, wt 11,
    wt 41, wt 7, wt 5, wt 3, wt 13, wt 11, wt 29, wt 7, wt 5, wt 3, wt 31, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 17, wt 29, wt 13, wt 11, wt 23,
    wt 7, wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11,
    wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 157, wt 13, wt 11, wt 43, wt 7, wt 5, wt 3, wt 13, wt 11, wt 31,
    wt 7, wt 5, wt 3, wt 23, wt 29, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 37, wt 7, wt 5, wt 3, wt 29, wt 29,
    wt 31, wt 23, wt 23, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 5, wt 3, wt 31, wt 19, wt 17, wt 19, wt 13,
    wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 3, wt 5, wt 3, wt 37, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3, wt 11, wt 23, wt 7,
    wt 5, wt 3, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 97, wt 7, wt 5, wt 3, wt 17, wt 17, wt 13, wt 11, wt 11,
    wt 7, wt 5, wt 3, wt 3, wt 29, wt 107, wt 67, wt 23, wt 29, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 31, wt 7,
    wt 5, wt 3, wt 23, wt 29, wt 19, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 7,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 19, wt 13, wt 11, wt 13, wt 7, wt 5, wt 3, wt 5, wt 3, wt 37, wt 7, wt 5, wt 3, wt 13, wt 11,
    wt 67, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 5, wt 3, wt 43, wt 19, wt 17, wt 19, wt 13, wt 11, wt 13, wt 7,
    wt 5, wt 3, wt 5, wt 3, wt 19, wt 17, wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 19, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 5, wt 3, wt 7, wt 5, wt 3, wt 43, wt 13, wt 11, wt 37, wt 7, wt 5, wt 3, wt 19, wt 17, wt 43, wt 13, wt 11,
    wt 19, wt 7, wt 5, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 19, wt 7, wt 5, wt 3, wt 11, wt 41, wt 7, wt 5, wt 3, wt 61, wt 31,
    wt 29, wt 43, wt 31, wt 23, wt 37, wt 19, wt 17, wt 31, wt 13, wt 11, wt 31, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 23, wt 7,
    wt 5, wt 3, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 3, wt 7, wt 5, wt 3, wt 17, wt 23, wt 13, wt 11, wt 17, wt 7, wt 5, wt 3,
    wt 7, wt 5, wt 3, wt 3, wt 13, wt 11, wt 43, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 29, wt 29, wt 37, wt 23, wt 23, wt 19, wt 17,
    wt 17, wt 13, wt 11, wt 11, wt 7, wt 5, wt 3, wt 3, wt 11, wt 17, wt 7, wt 5, wt 3, wt 31, wt 7, wt 5, wt 3, wt 17, wt 29, wt 13,
    wt 11, wt 23, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 79, wt 7, wt 5, wt 3, wt 7, wt 5, wt 3, wt 11, wt 53, wt 7, wt 5, wt 3]
end
end

end OMA.Sol_oeis_a020483_R1_H2_R1_H3

open OMA.Sol_oeis_a020483_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_oeis_a020483_R1_H2_R1.H3 := by
  intro n h1 h2
  by_cases c4001 : n ≤ 4500
  · exact C4001 n (by omega) c4001
  by_cases c4501 : n ≤ 5000
  · exact C4501 n (by omega) c4501
  exact C5001 n (by omega) h2
