import OMAReductions.R_oeis_a006881_R1_H2_R1_H2_R1

-- Source: https://oeis.org/A006881
-- Adapts the table method of https://github.com/lefttosolve2/open-math-agents/pull/386939
-- Credit: @PythonProgrammer77

open OMA.S_oeis_a006881

/- For an odd input, one product has to contain the prime 2. We keep
   2 implicit and verify strict ordering of all four factors. -/
private def oddWitness (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
    2 < p ∧ p < q ∧ q < r ∧ n = 2*p + q*r

private def primeTest (p : ℕ) : Bool :=
  decide (2 ≤ p ∧ p.minFac = p)

private lemma primeTest_sound {p : ℕ} (hp : primeTest p = true) : p.Prime :=
  Nat.prime_def_minFac.mpr (of_decide_eq_true hp)

private def checkOdd (start : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (p,q,r) :: rest =>
      primeTest p && primeTest q && primeTest r &&
      decide (2 < p ∧ p < q ∧ q < r ∧ start = 2*p + q*r) &&
      checkOdd (start + 2) rest

private theorem checkOdd_sound {start : ℕ} {rows : List (ℕ × ℕ × ℕ)}
    (h : checkOdd start rows = true) (i : ℕ) (hi : i < rows.length) :
    oddWitness (start + 2*i) := by
  induction rows generalizing start i with
  | nil => simp at hi
  | cons row rest ih =>
    rcases row with ⟨p,q,r⟩
    simp only [checkOdd, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hp, hq⟩, hr⟩, hrow⟩, tail⟩
    cases i with
    | zero =>
      exact ⟨p, q, r, primeTest_sound hp, primeTest_sound hq, primeTest_sound hr,
        by simpa using hrow⟩
    | succ j =>
      rw [show start + 2 * (j + 1) = start + 2 + 2*j by omega]
      exact ih tail j (by simpa using hi)

private def triples : List (ℕ × ℕ × ℕ) :=
  [(137, 7951, 12577),
   (421, 5081, 19681),
   (29, 4013, 24919),
   (89, 7907, 12647),
   (31, 4013, 24919),
   (389, 9433, 10601),
   (71, 7451, 13421),
   (907, 8387, 11923),
   (73, 7451, 13421),
   (701, 4211, 23747),
   (37, 4013, 24919),
   (97, 7907, 12647),
   (149, 7951, 12577),
   (397, 9433, 10601),
   (41, 4013, 24919),
   (101, 7907, 12647),
   (43, 4013, 24919),
   (103, 7907, 12647),
   (83, 7451, 13421),
   (439, 5081, 19681),
   (47, 4013, 24919),
   (107, 7907, 12647),
   (1999, 5717, 17491),
   (109, 7907, 12647),
   (89, 7451, 13421),
   (409, 9433, 10601),
   (53, 4013, 24919),
   (113, 7907, 12647),
   (2239, 8693, 11503),
   (449, 5081, 19681),
   (167, 7951, 12577),
   (1423, 9133, 10949),
   (59, 4013, 24919),
   (653, 5519, 18119),
   (61, 4013, 24919),
   (419, 9433, 10601),
   (101, 7451, 13421),
   (421, 9433, 10601),
   (103, 7451, 13421),
   (659, 5519, 18119),
   (67, 4013, 24919),
   (127, 7907, 12647),
   (107, 7451, 13421),
   (463, 5081, 19681),
   (71, 4013, 24919),
   (131, 7907, 12647),
   (73, 4013, 24919),
   (431, 9433, 10601),
   (113, 7451, 13421),
   (433, 9433, 10601),
   (347, 6781, 14747),
   (137, 7907, 12647),
   (79, 4013, 24919),
   (139, 7907, 12647),
   (191, 7951, 12577),
   (439, 9433, 10601),
   (83, 4013, 24919),
   (677, 5519, 18119),
   (547, 6701, 14923),
   (443, 9433, 10601),
   (197, 7951, 12577),
   (1447, 5479, 18251),
   (89, 4013, 24919),
   (149, 7907, 12647),
   (2503, 5381, 18583),
   (151, 7907, 12647),
   (131, 7451, 13421),
   (487, 5081, 19681),
   (557, 6701, 14923),
   (761, 4211, 23747),
   (97, 4013, 24919),
   (157, 7907, 12647),
   (3, 5441, 18379),
   (457, 9433, 10601),
   (5, 5441, 18379),
   (971, 4337, 23057),
   (7, 5441, 18379),
   (163, 7907, 12647),
   (683, 9719, 10289),
   (463, 9433, 10601),
   (11, 5441, 18379),
   (167, 7907, 12647),
   (13, 5441, 18379),
   (467, 9433, 10601),
   (149, 7451, 13421),
   (1009, 4049, 24697),
   (17, 5441, 18379),
   (3, 9689, 10321),
   (19, 5441, 18379),
   (5, 9689, 10321),
   (227, 7951, 12577),
   (7, 9689, 10321),
   (23, 5441, 18379),
   (179, 7907, 12647),
   (3, 7687, 13009),
   (11, 9689, 10321),
   (5, 7687, 13009),
   (13, 9689, 10321),
   (7, 7687, 13009),
   (719, 5519, 18119),
   (31, 5441, 18379),
   (17, 9689, 10321),
   (11, 7687, 13009),
   (19, 9689, 10321),
   (13, 7687, 13009),
   (191, 7907, 12647),
   (37, 5441, 18379),
   (23, 9689, 10321),
   (17, 7687, 13009),
   (1009, 8387, 11923),
   (19, 7687, 13009),
   (197, 7907, 12647),
   (43, 5441, 18379),
   (29, 9689, 10321),
   (23, 7687, 13009),
   (31, 9689, 10321),
   (47, 5441, 18379),
   (809, 4211, 23747),
   (607, 6701, 14923),
   (503, 9433, 10601),
   (29, 7687, 13009),
   (37, 9689, 10321),
   (31, 7687, 13009),
   (743, 5519, 18119),
   (151, 4013, 24919),
   (41, 9689, 10321),
   (191, 7451, 13421),
   (43, 9689, 10321),
   (37, 7687, 13009),
   (3, 7589, 13177),
   (61, 5441, 18379),
   (5, 7589, 13177),
   (41, 7687, 13009),
   (7, 7589, 13177),
   (43, 7687, 13009),
   (827, 4211, 23747),
   (67, 5441, 18379),
   (11, 7589, 13177),
   (47, 7687, 13009),
   (13, 7589, 13177),
   (71, 5441, 18379),
   (227, 7907, 12647),
   (73, 5441, 18379),
   (17, 7589, 13177),
   (53, 7687, 13009),
   (19, 7589, 13177),
   (173, 4013, 24919),
   (233, 7907, 12647),
   (79, 5441, 18379),
   (23, 7589, 13177)]

set_option maxHeartbeats 2400000 in
private theorem checked : checkOdd 100000001 triples = true := by
  decide +kernel

private theorem odd_band {n : ℕ} (lo : 100000000 < n) (hi : n ≤ 100000300)
    (hodd : n % 2 = 1) : oddWitness n := by
  have len : triples.length = 150 := by decide +kernel
  let i := (n - 100000001) / 2
  have bound : i < triples.length := by rw [len]; dsimp [i]; omega
  have eq : n = 100000001 + 2*i := by dsimp [i]; omega
  exact eq.symm ▸ checkOdd_sound checked i bound

private theorem sum_of_oddWitness {n : ℕ} (h : oddWitness n) : IsSumOfTwo n := by
  obtain ⟨p, q, r, hp, hq, hr, h2p, _, hqr, heq⟩ := h
  exact ⟨2*p, q*r, ⟨2, p, Nat.prime_two, hp, ne_of_lt h2p, rfl⟩,
    ⟨q, r, hq, hr, ne_of_lt hqr, rfl⟩, heq⟩

theorem OMA.solution : OMA.R_oeis_a006881_R1_H2_R1_H2_R1.H1 := by
  intro n lo hi h4 _
  exact sum_of_oddWitness (odd_band lo hi (by omega))
