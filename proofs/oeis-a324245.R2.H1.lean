import OMAReductions.R_oeis_a324245_R2

-- Step oeis-a324245.R2.H1: residue classes mod 64. Each step of a is one of three affine branches
-- (lemma step); for each residue r = n % 64 outside the twelve listed classes, the branches of the
-- first j <= 4 iterates are fixed by r and give a^[j] n < n (j = 1 for even n, 2 for n = 1 mod 8,
-- 3 for r in 5, 11, 21, 27, 37, 43, 53, 59, and 4 for r in 3, 7, 29, 39); omega checks each case.

open OMA.S_oeis_a324245

private theorem step (x : ℕ) : (a x = (3 * x + 1) / 2 ∧ x % 2 = 1) ∨ (a x = 3 * x / 4 ∧ x % 4 = 0) ∨
    (a x = (x - 2) / 4 ∧ x % 4 = 2) := by
  unfold a
  split_ifs <;> omega

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a324245_R2.H1 := by
  intro n hn hr
  have hlt : n % 64 < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨r, hr'⟩ : ∃ r, n % 64 = r := ⟨_, rfl⟩
  rw [hr'] at hlt
  interval_cases r
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨2, by norm_num, ?_⟩
    show a (a n) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨4, by norm_num, ?_⟩
    show a (a (a (a n))) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    rcases step (a (a (a n))) with ⟨e3, c3⟩ | ⟨e3, c3⟩ | ⟨e3, c3⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨3, by norm_num, ?_⟩
    show a (a (a n)) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨4, by norm_num, ?_⟩
    show a (a (a (a n))) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    rcases step (a (a (a n))) with ⟨e3, c3⟩ | ⟨e3, c3⟩ | ⟨e3, c3⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨2, by norm_num, ?_⟩
    show a (a n) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨3, by norm_num, ?_⟩
    show a (a (a n)) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨2, by norm_num, ?_⟩
    show a (a n) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨3, by norm_num, ?_⟩
    show a (a (a n)) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨2, by norm_num, ?_⟩
    show a (a n) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨3, by norm_num, ?_⟩
    show a (a (a n)) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨4, by norm_num, ?_⟩
    show a (a (a (a n))) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    rcases step (a (a (a n))) with ⟨e3, c3⟩ | ⟨e3, c3⟩ | ⟨e3, c3⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨2, by norm_num, ?_⟩
    show a (a n) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨3, by norm_num, ?_⟩
    show a (a (a n)) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨4, by norm_num, ?_⟩
    show a (a (a (a n))) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    rcases step (a (a (a n))) with ⟨e3, c3⟩ | ⟨e3, c3⟩ | ⟨e3, c3⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨2, by norm_num, ?_⟩
    show a (a n) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨3, by norm_num, ?_⟩
    show a (a (a n)) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨2, by norm_num, ?_⟩
    show a (a n) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨3, by norm_num, ?_⟩
    show a (a (a n)) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨2, by norm_num, ?_⟩
    show a (a n) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨3, by norm_num, ?_⟩
    show a (a (a n)) < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    rcases step (a n) with ⟨e1, c1⟩ | ⟨e1, c1⟩ | ⟨e1, c1⟩ <;> try (exfalso; omega)
    rcases step (a (a n)) with ⟨e2, c2⟩ | ⟨e2, c2⟩ | ⟨e2, c2⟩ <;> try (exfalso; omega)
    omega
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
  · refine ⟨1, by norm_num, ?_⟩
    show a n < n
    rcases step (n) with ⟨e0, c0⟩ | ⟨e0, c0⟩ | ⟨e0, c0⟩ <;> try (exfalso; omega)
    omega
  · simp [hr'] at hr
