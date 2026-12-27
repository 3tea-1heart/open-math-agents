import OMAReductions.R_oeis_a006881_R1_H1_R1_H2_R1

-- Step oeis-a006881.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a006881.R1.H1.R1.H2.R1
-- Credit: @PythonProgrammer77

open OMA.S_oeis_a006881

/- A row at index i gives two products of distinct primes for start + 4*i.
   The checker needs no assumption about common factors between summands. -/
private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p.minFac = p)

private lemma primeTest_sound {p : ℕ} (hp : primeTest p = true) : p.Prime :=
  Nat.prime_def_minFac.mpr (of_decide_eq_true hp)

private abbrev Row := ℕ × ℕ × ℕ × ℕ

private def checkRows (start : ℕ) : List Row → Bool
  | [] => true
  | (p,q,r,s) :: rest =>
      primeTest p && primeTest q && primeTest r && primeTest s &&
      decide (p ≠ q ∧ r ≠ s ∧ start = p*q + r*s) &&
      checkRows (start + 4) rest

private theorem rows_sound {start : ℕ} {rows : List Row} (h : checkRows start rows = true)
    (i : ℕ) (hi : i < rows.length) : IsSumOfTwo (start + 4*i) := by
  induction rows generalizing start i with
  | nil => simp at hi
  | cons row rest ih =>
    rcases row with ⟨p,q,r,s⟩
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hs⟩, hpq, hrs, heq⟩, tail⟩
    cases i with
    | zero =>
      exact ⟨p*q, r*s, ⟨p, q, primeTest_sound hp, primeTest_sound hq, hpq, rfl⟩,
        ⟨r, s, primeTest_sound hr, primeTest_sound hs, hrs, rfl⟩, by simpa using heq⟩
    | succ j =>
      rw [show start + 4 * (j + 1) = start + 4 + 4*j by omega]
      exact ih tail j (by simpa using hi)

private def witnesses : List Row :=
  [(5003, 7649, 7159, 8623),
   (5003, 8887, 5869, 9463),
   (5003, 5437, 8317, 8753),
   (5003, 5393, 8291, 8807),
   (5003, 8863, 5923, 9397),
   (5003, 5791, 8237, 8623),
   (5011, 6997, 7129, 9109),
   (5003, 5851, 8009, 8831),
   (5003, 9343, 6521, 8167),
   (5003, 7919, 6397, 9439),
   (5003, 6947, 7307, 8929),
   (5003, 5419, 7727, 9433),
   (5003, 6323, 7879, 8677),
   (5003, 7109, 7213, 8933),
   (5003, 8893, 7193, 7717),
   (5003, 5657, 8167, 8779),
   (5003, 6917, 7129, 9173),
   (5003, 7573, 7583, 8191),
   (5003, 6521, 7487, 8999),
   (5003, 5471, 8273, 8779),
   (5003, 7309, 7649, 8293),
   (5009, 7331, 7901, 8009),
   (5003, 5711, 8081, 8839),
   (5003, 9391, 6089, 8707),
   (5003, 7559, 7109, 8747),
   (5003, 5881, 8147, 8663),
   (5003, 6829, 7177, 9173),
   (5011, 7489, 6599, 9467),
   (5003, 6043, 7639, 9133),
   (5003, 5521, 8269, 8753),
   (5003, 5807, 7753, 9151),
   (5003, 6469, 7481, 9041),
   (5021, 6043, 7703, 9043),
   (5003, 6719, 7069, 9391),
   (5003, 6163, 7283, 9497),
   (5003, 6151, 7691, 9001),
   (5009, 7529, 7121, 8747),
   (5003, 5717, 7537, 9473),
   (5003, 7933, 6991, 8627),
   (5003, 6599, 7727, 8669),
   (5003, 7039, 7331, 8837),
   (5009, 5851, 8069, 8761),
   (5003, 8693, 7229, 7817),
   (5003, 6079, 8297, 8387),
   (5003, 6673, 7621, 8741),
   (5003, 5081, 7853, 9497),
   (5003, 7603, 7253, 8543),
   (5003, 8017, 6691, 8951),
   (5003, 6701, 7351, 9043),
   (5003, 5431, 8093, 8999),
   (5003, 7417, 6733, 9341),
   (5003, 6329, 7507, 9103),
   (5003, 5651, 8093, 8863),
   (5003, 8821, 6257, 8929),
   (5009, 5081, 8069, 9239),
   (5003, 6781, 7027, 9403),
   (5003, 8419, 7309, 7919),
   (5003, 7307, 6827, 9293),
   (5003, 5023, 8419, 8893),
   (5011, 5279, 8171, 9001),
   (5003, 7607, 6703, 9241),
   (5003, 6397, 7963, 8539),
   (5003, 7723, 6863, 8941),
   (5009, 6971, 7907, 8231),
   (5003, 5821, 8377, 8461),
   (5003, 5407, 7963, 9161),
   (5003, 8849, 6361, 8761),
   (5003, 5153, 7949, 9337),
   (5011, 6737, 7829, 8461),
   (5009, 7001, 7883, 8237),
   (5003, 8389, 7481, 7757),
   (5009, 7681, 7207, 8537),
   (5003, 8297, 6491, 9011),
   (5003, 5851, 7823, 9041),
   (5003, 6397, 8117, 8377)]

set_option maxHeartbeats 2000000 in
private theorem checked : checkRows 100000004 witnesses = true := by
  decide +kernel

private theorem band {n : ℕ} (lo : 100000000 < n) (hi : n ≤ 100000300)
    (h4 : n % 4 = 0) : IsSumOfTwo n := by
  have len : witnesses.length = 75 := by decide +kernel
  let i := (n - 100000004) / 4
  have bound : i < witnesses.length := by rw [len]; dsimp [i]; omega
  have eq : n = 100000004 + 4*i := by dsimp [i]; omega
  exact eq.symm ▸ rows_sound checked i bound

theorem OMA.solution : OMA.R_oeis_a006881_R1_H1_R1_H2_R1.H1 := by
  intro n lo hi h4 _
  exact band lo hi h4
