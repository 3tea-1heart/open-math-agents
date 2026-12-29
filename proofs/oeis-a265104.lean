import OMAStatements.S_oeis_a265104

open OMA.S_oeis_a265104

private def nz (x : ℕ) : Prop := 2 ∉ Nat.digits 3 x

private lemma luc3 (a b r t : ℕ) (hr : r < 3) (ht : t < 3) :
    (3 * a + r).choose (3 * b + t) % 3 = (r.choose t * a.choose b) % 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa [Nat.ModEq, show (3 * a + r) % 3 = r by omega, show (3 * a + r) / 3 = a by omega,
    show (3 * b + t) % 3 = t by omega, show (3 * b + t) / 3 = b by omega] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 3) (n := 3 * a + r) (k := 3 * b + t))

private lemma nz_s {s r : ℕ} (hr : r < 3) : nz (3 * s + r) ↔ r ≠ 2 ∧ nz s := by
  rcases eq_or_ne (3 * s + r) 0 with h0 | h
  · obtain ⟨rfl, rfl⟩ : s = 0 ∧ r = 0 := by omega
    simp [nz]
  · unfold nz; rw [Nat.digits_def' (by decide) (by omega), show (3 * s + r) % 3 = r by omega,
      show (3 * s + r) / 3 = s by omega, List.mem_cons]
    simp [not_or, eq_comm]

private lemma nz0 (s : ℕ) : nz (3 * s) ↔ nz s := by simpa using nz_s (s := s) (r := 0) (by decide)
private lemma nz1 (s : ℕ) : nz (3 * s + 1) ↔ nz s := by simpa using nz_s (s := s) (r := 1) (by decide)
private lemma nz2 (s : ℕ) : ¬ nz (3 * s + 2) := by simpa using nz_s (s := s) (r := 2) (by decide)

private lemma hB (q : ℕ) : (2 * q).choose q % 3 ≠ 0 ↔ nz q := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rcases eq_or_ne q 0 with rfl | hq; · simp [nz]
    rw [show q = 3 * (q / 3) + q % 3 by omega, nz_s (by omega)]
    have hq3 := ih (q / 3) (by omega)
    rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with h | h | h
    · rw [h, show 2 * (3 * (q / 3) + 0) = 3 * (2 * (q / 3)) + 0 by ring, luc3 _ _ 0 0 (by decide) (by decide)]
      simp [hq3]
    · rw [h, show 2 * (3 * (q / 3) + 1) = 3 * (2 * (q / 3)) + 2 by ring, luc3 _ _ 2 1 (by decide) (by decide)]
      rw [show Nat.choose 2 1 = 2 by decide]; simp [← hq3]; omega
    · rw [h, show 2 * (3 * (q / 3) + 2) = 3 * (2 * (q / 3) + 1) + 1 by ring, luc3 _ _ 1 2 (by decide) (by decide)]
      simp

private lemma hD (q : ℕ) : (2 * q + 1).choose q % 3 ≠ 0 ↔ nz (q + 1) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    rw [show q = 3 * (q / 3) + q % 3 by omega]
    rcases (show q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 by omega) with h | h | h
    · rw [h, show 2 * (3 * (q / 3) + 0) + 1 = 3 * (2 * (q / 3)) + 1 by ring,
        luc3 _ _ 1 0 (by decide) (by decide)]; simp [nz1, hB]
    · rw [h, show 2 * (3 * (q / 3) + 1) + 1 = 3 * (2 * (q / 3) + 1) + 0 by ring,
        luc3 _ _ 0 1 (by decide) (by decide)]; simp [show 3 * (q / 3) + 1 + 1 = 3 * (q / 3) + 2 by ring, nz2]
    · rw [h, show 2 * (3 * (q / 3) + 2) + 1 = 3 * (2 * (q / 3) + 1) + 2 by ring,
        luc3 _ _ 2 2 (by decide) (by decide), show 3 * (q / 3) + 2 + 1 = 3 * (q / 3 + 1) by ring, nz0]
      simp [ih (q / 3) (by omega)]

private lemma hC (n : ℕ) : ¬ 3 ∣ catalan n ↔ nz n ∨ nz (n + 1) := by
  have hcat : catalan n + (2 * n).choose (n + 1) = (2 * n).choose n := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
    have h1 := succ_mul_catalan_eq_centralBinom n
    rw [Nat.centralBinom_eq_two_mul_choose] at h1
    have h2 := Nat.choose_succ_right_eq (2 * n) n
    rw [show 2 * n - n = n by omega] at h2
    rw [mul_add, h1, mul_comm (n + 1), h2, Nat.succ_eq_add_one]; ring
  let q := n / 3
  rw [Nat.dvd_iff_mod_eq_zero]
  rw [show n = 3 * q + n % 3 by omega] at hcat ⊢
  rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
  · rw [h, add_zero] at hcat ⊢
    have h1 := luc3 (2 * q) q 0 0 (by decide) (by decide)
    have h2 := luc3 (2 * q) q 0 1 (by decide) (by decide)
    simp only [add_zero, show 3 * (2 * q) = 2 * (3 * q) by ring, Nat.choose_zero_right, one_mul,
      Nat.choose_zero_succ, zero_mul, Nat.zero_mod] at h1 h2
    simp [nz0, nz1, ← hB q]; omega
  · rw [h] at hcat ⊢
    have h1 := luc3 (2 * q) q 2 1 (by decide) (by decide)
    have h2 := luc3 (2 * q) q 2 2 (by decide) (by decide)
    rw [show 3 * (2 * q) + 2 = 2 * (3 * q + 1) by ring] at h1 h2
    rw [show Nat.choose 2 1 = 2 by decide] at h1
    rw [show 3 * q + 2 = 3 * q + 1 + 1 by ring, Nat.choose_self, one_mul] at h2
    simp [show 3 * q + 1 + 1 = 3 * q + 2 by ring, nz1, nz2, ← hB q]; omega
  · rw [h] at hcat ⊢
    have h1 := luc3 (2 * q + 1) q 1 2 (by decide) (by decide)
    have h2 := luc3 (2 * q + 1) (q + 1) 1 0 (by decide) (by decide)
    rw [show 3 * (2 * q + 1) + 1 = 2 * (3 * q + 2) by ring] at h1 h2
    rw [show Nat.choose 1 2 = 0 by decide, zero_mul, Nat.zero_mod] at h1
    rw [show 3 * (q + 1) + 0 = 3 * q + 2 + 1 by ring, Nat.choose_zero_right, one_mul,
      Nat.choose_symm_of_eq_add (show 2 * q + 1 = (q + 1) + q by omega)] at h2
    simp [show 3 * q + 2 + 1 = 3 * (q + 1) by ring, nz0, nz2, ← hD q]; omega

private lemma hC9 (s r : ℕ) (hr : r < 9) :
    ¬ 3 ∣ catalan (9 * s + r) ↔ (r < 5 ∧ nz s) ∨ (r = 8 ∧ nz (s + 1)) := by
  rw [hC, show 9 * s + r = 3 * (3 * s + r / 3) + r % 3 by omega,
    show 3 * (3 * s + r / 3) + r % 3 + 1 = 3 * (3 * s + (r + 1) / 3) + (r + 1) % 3 by omega]
  interval_cases r <;> simp [show 3 * s + 3 = 3 * (s + 1) by ring, nz0, nz1, nz2]

private lemma gap_iff (m : ℕ) : IsGapNumber m ↔ ∃ s, nz (s + 1) ∧ m = 9 * s + 8 := by
  constructor
  · rintro ⟨hm, h1, h2⟩
    let s := m / 9; let r := m % 9
    have hm' : m = 9 * s + r := (Nat.div_add_mod m 9).symm
    have hr : r < 9 := Nat.mod_lt _ (by decide)
    rw [hm'] at hm h1 h2
    have hc := (hC9 s r hr).1 h1
    rcases (show r = 0 ∨ r = 8 ∨ (1 ≤ r ∧ r ≤ 4) by omega) with h | h | ⟨hlo, hhi⟩
    · have hs : 0 < s := by omega
      exact absurd h2 (by rw [show 9 * s + r - 1 = 9 * (s - 1) + 8 by omega]
                          exact (hC9 (s - 1) 8 (by decide)).2 (.inr ⟨rfl, by rw [Nat.sub_add_cancel hs]; simpa [h] using hc⟩))
    · exact ⟨s, by simpa [h] using hc, by omega⟩
    · exact absurd h2 (by rw [show 9 * s + r - 1 = 9 * s + (r - 1) by omega]
                          exact (hC9 s (r - 1) (by omega)).2 (.inl ⟨by omega, (hc.resolve_right (by omega)).2⟩))
  · rintro ⟨s, hs, rfl⟩
    exact ⟨by omega, (hC9 s 8 (by decide)).2 (.inr ⟨rfl, hs⟩),
      by_contra fun h => by rw [show 9 * s + 8 - 1 = 9 * s + 7 by omega] at h; simp [hC9 s 7 (by decide)] at h⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a265104.main := by
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun g hg => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := (gap_iff m).1 hm
    refine ⟨Nat.count (fun x => 2 ∉ Nat.digits 3 x) (s + 1), ?_, ?_⟩
    · have h1 : Nat.count (fun x => 2 ∉ Nat.digits 3 x) 1 = 1 := by simp [Nat.count_succ, Nat.count_zero]
      exact h1 ▸ Nat.count_monotone _ (by omega)
    · simp only [a, A265100, A005836, Nat.add_sub_cancel, Nat.nth_count (p := fun x => 2 ∉ Nat.digits 3 x) hs]; omega
  · obtain ⟨s, hs, rfl⟩ := (gap_iff m).1 hm
    refine ⟨fun i hi => ?_, by_contra fun h => by rw [show 9 * s + 8 + 6 = 9 * (s + 1) + 5 by ring] at h; simp [hC9 (s + 1) 5 (by decide)] at h⟩
    rcases eq_or_ne i 0 with rfl | hi0
    · exact (hC9 s 8 (by decide)).2 (.inr ⟨rfl, hs⟩)
    · rw [show 9 * s + 8 + i = 9 * (s + 1) + (i - 1) by omega]
      exact (hC9 (s + 1) (i - 1) (by omega)).2 (.inl ⟨by omega, hs⟩)
  · obtain ⟨s, hs, rfl⟩ := (gap_iff g).1 hg
    exact (gap_iff _).2 ⟨3 * s + 2, by rwa [show 3 * s + 2 + 1 = 3 * (s + 1) by ring, nz0], by ring⟩
