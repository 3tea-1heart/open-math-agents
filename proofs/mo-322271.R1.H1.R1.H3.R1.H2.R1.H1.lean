import OMAReductions.R_mo_322271_R1_H1_R1_H3_R1_H2_R1

-- Step mo-322271.R1.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction mo-322271.R1.H1.R1.H3.R1.H2.R1
-- Credit: @SultanovIlnur

private def rep4 : ℕ → ℕ
  | 0 => 1
  | d + 1 => let x := rep4 d; x ||| (x <<< (4 * 2 ^ d))

private lemma testBit_rep4 : ∀ d k : ℕ, k < 2 ^ d → (rep4 d).testBit (4 * k) = true
  | 0, k, hk => by
    have : k = 0 := by omega
    subst this; rfl
  | d + 1, k, hk => by
    simp only [rep4, Nat.testBit_or, Bool.or_eq_true]
    by_cases h : k < 2 ^ d
    · exact Or.inl (testBit_rep4 d k h)
    · right
      rw [Nat.testBit_shiftLeft]
      have hge : 4 * 2 ^ d ≤ 4 * k := by omega
      have hsub : 4 * k - 4 * 2 ^ d = 4 * (k - 2 ^ d) := by omega
      simp only [decide_eq_true hge, Bool.true_and, hsub]
      exact testBit_rep4 d (k - 2 ^ d) (by omega)

private lemma eq_zero_of_testBit_one {j : ℕ} (h : (1 : ℕ).testBit j = true) : j = 0 := by
  cases j with
  | zero => rfl
  | succ k =>
    exfalso
    have hf : (1 : ℕ).testBit (k + 1) = false := by
      rw [Nat.testBit_succ]; simp
    rw [hf] at h
    exact Bool.noConfusion h

private def mkA (x2 : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => mkA x2 k ||| (1 <<< (k * k + x2 * x2))

private lemma mkA_spec (x2 : ℕ) : ∀ k n : ℕ, (mkA x2 k).testBit n = true →
    ∃ x1, x1 < k ∧ x1 ^ 2 + x2 ^ 2 = n
  | 0, n, h => by simp [mkA] at h
  | k + 1, n, h => by
    simp only [mkA, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x1, hx1, heq⟩ := mkA_spec x2 k n h
      exact ⟨x1, by omega, heq⟩
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      have hz := eq_zero_of_testBit_one h.2
      exact ⟨k, by omega, by simp only [sq]; omega⟩

private def mkB3 (A x2 : ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 =>
    let x3 := x2 + 1 + 2 * c
    mkB3 A x2 c ||| (A <<< (x3 * x3))

private lemma mkB3_spec (A x2 : ℕ) : ∀ c n : ℕ, (mkB3 A x2 c).testBit n = true →
    ∃ x3, x2 ≤ x3 ∧ x3 % 2 = (x2 + 1) % 2 ∧ x3 ^ 2 ≤ n ∧ A.testBit (n - x3 ^ 2) = true
  | 0, n, h => by simp [mkB3] at h
  | c + 1, n, h => by
    simp only [mkB3, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact mkB3_spec A x2 c n h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      refine ⟨x2 + 1 + 2 * c, by omega, by omega, ?_, ?_⟩
      · simp only [sq]; exact h.1
      · simp only [sq]; exact h.2

private def coverAll3 (p cap : ℕ) : List ℕ → ℕ
  | [] => 0
  | x2 :: xs =>
    if (x2 + 1) % 2 = p then
      coverAll3 p cap xs ||| mkB3 (mkA x2 (x2 + 1)) x2 ((cap - x2) / 2 + 1)
    else
      coverAll3 p cap xs

private lemma coverAll3_spec (p cap : ℕ) : ∀ L : List ℕ, ∀ n : ℕ,
    (coverAll3 p cap L).testBit n = true →
    OMA.S_mo_322271.Rep n (fun _ _ z => z % 2 = p)
  | [], n, h => by simp [coverAll3] at h
  | x2 :: xs, n, h => by
    simp only [coverAll3] at h
    split_ifs at h with hp
    · simp only [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact coverAll3_spec p cap xs n h
      · obtain ⟨x3, hx23, hp3, hle, hA⟩ :=
          mkB3_spec (mkA x2 (x2 + 1)) x2 ((cap - x2) / 2 + 1) n h
        obtain ⟨x1, hx1, heq⟩ := mkA_spec x2 (x2 + 1) (n - x3 ^ 2) hA
        exact ⟨x1, x2, x3, by omega, hx23, by omega, hp3.trans hp⟩
    · exact coverAll3_spec p cap xs n h

private lemma testBit_of_mask {R s d k : ℕ} (hm : ((R >>> s) &&& rep4 d) = rep4 d)
    (hk : k < 2 ^ d) : R.testBit (s + 4 * k) = true := by
  have h1 := congr_arg (fun x => x.testBit (4 * k)) hm
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_rep4 d k hk, Bool.and_true] at h1
  exact h1

private def L_odd : List ℕ :=
  [22, 38, 52, 60, 62, 72, 80, 84, 86, 88, 90, 92, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 120, 122, 126, 132, 134, 138, 150]

private def L_even : List ℕ :=
  [21, 33, 39, 57, 63, 65, 69, 71, 75, 77, 81, 83, 85, 89, 91, 93, 95, 97, 99, 103, 105, 107, 109, 111, 113, 115, 119, 123, 125, 129, 131, 135]

private theorem ok_odd :
    (((coverAll3 1 243 L_odd) >>> 25885) &&& rep4 13) = rep4 13 := by
  decide +kernel

private theorem ok_even :
    (((coverAll3 0 243 L_even) >>> 25886) &&& rep4 13) = rep4 13 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_322271_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n hlo hhi hmod _ _
  rcases hmod with h1 | h2
  · have hpar : n % 2 = 1 := by omega
    have hk : (n - 25885) / 4 < 2 ^ 13 := by omega
    have hn : 25885 + 4 * ((n - 25885) / 4) = n := by omega
    have hb := testBit_of_mask ok_odd hk
    rw [hn] at hb
    simpa [hpar] using coverAll3_spec 1 243 L_odd n hb
  · have hpar : n % 2 = 0 := by omega
    have hk : (n - 25886) / 4 < 2 ^ 13 := by omega
    have hn : 25886 + 4 * ((n - 25886) / 4) = n := by omega
    have hb := testBit_of_mask ok_even hk
    rw [hn] at hb
    simpa [hpar] using coverAll3_spec 0 243 L_even n hb
