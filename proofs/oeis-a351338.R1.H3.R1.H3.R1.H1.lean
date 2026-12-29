import OMAReductions.R_oeis_a351338_R1_H3_R1_H3_R1

/-!
# Four cubes on the interval from 20001 through 20300

Only n = 9m + 4 and n = 9m + 5 occur in the statement, so 68 witnesses suffice.
They are listed in increasing order of n: a row (a, b, c, d) gives
n = a³ + b³ + (-c)³ + (-d)³ with c + d > 0. The kernel checks every row.
No cube-freeness or quadratic norm assumption is needed.

Shortened from the accepted proof of this step in pull request 385756, which
tabulates a witness for each of the 300 integers in the interval.
-/

theorem OMA.solution : OMA.R_oeis_a351338_R1_H3_R1_H3_R1.H1 := by
  have key : ∀ i < 300, i % 9 = 1 ∨ i % 9 = 2 →
      let (a, b, c, d) := ([
    (1, 28, -25, 26), (2, 29, 13, 13), (22, 76, 29, 74), (26, 29, 1, 28), (7, 55, 35, 47),
    (2, 29, -26, 28), (4, 31, 17, 17), (8, 50, -23, 49), (31, 55, 8, 56), (20, 23, 4, 4),
    (10, 31, 14, 20), (5, 32, 13, 22), (7, 73, 38, 68), (5, 95, 19, 94), (7, 43, 17, 38),
    (2, 86, 61, 73), (13, 37, 2, 32), (5, 29, 7, 16), (10, 28, 5, 14), (2, 83, 7, 82),
    (22, 64, 47, 53), (23, 53, 7, 52), (-11, 28, 2, 8), (20, 23, 1, 4), (1, 28, 8, 11),
    (20, 23, -2, 4), (22, 31, 14, 26), (5, 29, 13, 13), (10, 94, 32, 92), (41, 41, 4, 49),
    (7, 40, 11, 35), (17, 38, 7, 34), (4, 37, -13, 32), (26, 35, 10, 34), (22, 22, -19, 20),
    (-43, 47, 4, 16), (7, 31, -13, 23), (20, 23, 1, 1), (4, 28, 8, 11), (23, 23, 4, 16),
    (7, 58, -7, 56), (5, 86, 61, 73), (31, 52, 11, 53), (14, 26, 4, 4), (10, 28, 2, 14),
    (5, 83, 7, 82), (1, 28, -10, 14), (14, 29, 4, 19), (34, 79, 5, 80), (-43, 47, 1, 16),
    (31, 91, 71, 74), (-16, 29, 1, 4), (49, 76, 29, 80), (2, 29, 4, 16), (7, 49, 35, 38),
    (8, 86, 13, 85), (28, 85, 47, 80), (14, 26, 1, 4), (-59, 61, 2, 11), (14, 26, -2, 4),
    (22, 22, 8, 8), (14, 29, 1, 19), (28, 49, -58, 68), (2, 29, -14, 19), (10, 28, 11, 11),
    (-16, 29, 1, 1), (19, 28, 8, 20), (2, 29, 1, 16)
        ] : List (ℤ × ℤ × ℤ × ℤ))[i / 9 * 2 + i % 9 - 1]!;
      -c + -d < 0 ∧ ((20001 + i : ℕ) : ℤ) = a ^ 3 + b ^ 3 + (-c) ^ 3 + (-d) ^ 3 := by
    decide +kernel
  intro n lo hi hn _ _
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le lo
  exact ⟨_, _, _, _, key i (by omega) (by omega)⟩
