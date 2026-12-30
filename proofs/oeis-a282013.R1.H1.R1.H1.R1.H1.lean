import OMAReductions.R_oeis_a282013_R1_H1_R1_H1_R1

open OMA.S_oeis_a282013

private abbrev Witness := ℕ × ℕ × ℕ × ℕ × ℕ

private def checkOne (n : ℕ) (w : Witness) : Bool :=
  let (rx, r, y, z, u) := w
  let x := rx * rx
  (49 * x + 48 * y == r * r + 48 * z) && (x * x + y * y + z * z + u * u == n)

private def checkList : ℕ → List Witness → Bool
  | _, [] => true
  | n, w :: ws => checkOne n w && checkList (n + 1) ws

private lemma checkList_mem {start : ℕ} {L : List Witness}
    (h : checkList start L = true) (k : ℕ) (hk : k < L.length) :
    ∃ w, checkOne (start + k) w = true := by
  induction L generalizing start k with
  | nil => simp at hk
  | cons w ws ih =>
    simp only [checkList, Bool.and_eq_true] at h
    cases k with
    | zero => exact ⟨w, by simpa using h.1⟩
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hk
      obtain ⟨w', hw'⟩ := ih h.2 k hk
      refine ⟨w', ?_⟩
      have heq : start + 1 + k = start + (k + 1) := by omega
      rwa [heq] at hw'

private lemma P_of_checkOne {n rx r y z u : ℕ}
    (h : checkOne n (rx, r, y, z, u) = true) :
    P n (rx * rx) y z u := by
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨⟨rx, rfl⟩, ⟨(r : ℤ), ?_⟩, ?_⟩
  · have h1 : (49 * (rx * rx) + 48 * y : ℤ) = (r * r + 48 * z : ℤ) := by
      exact_mod_cast h.1
    push_cast at h1 ⊢
    linarith
  · simpa [sq] using h.2

private lemma finite_P (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  let B : Set (ℕ × ℕ × ℕ × ℕ) :=
    Set.Iic n ×ˢ Set.Iic n ×ˢ Set.Iic n ×ˢ Set.Iic n
  have hB : B.Finite :=
    (Set.finite_Iic n).prod ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))
  refine hB.subset ?_
  rintro ⟨x, y, z, u⟩ ⟨_, _, hsum⟩
  dsimp only at hsum
  have h1 : x ≤ x ^ 2 := by nlinarith
  have h2 : y ≤ y ^ 2 := by nlinarith
  have h3 : z ≤ z ^ 2 := by nlinarith
  have h4 : u ≤ u ^ 2 := by nlinarith
  simp only [B, Set.mem_prod, Set.mem_Iic]
  exact ⟨by omega, by omega, by omega, by omega⟩

private def t0 : List Witness := [
  (0, 0, 0, 0, 0), (0, 0, 0, 0, 1), (0, 0, 1, 1, 0), (0, 0, 1, 1, 1), (0, 0, 0, 0, 2), (1, 7, 0, 0, 2),
  (0, 0, 1, 1, 2), (1, 7, 1, 1, 2), (0, 0, 2, 2, 0), (0, 0, 0, 0, 3), (0, 12, 3, 0, 1), (0, 0, 1, 1, 3),
  (0, 0, 2, 2, 2), (0, 12, 3, 0, 2), (1, 1, 2, 3, 0), (1, 1, 1, 2, 3), (0, 0, 0, 0, 4), (0, 0, 2, 2, 3),
  (0, 0, 1, 1, 4), (0, 0, 3, 3, 1), (1, 7, 3, 3, 1), (0, 12, 4, 1, 2), (0, 0, 3, 3, 2), (1, 1, 2, 3, 3),
  (0, 0, 2, 2, 4)
]

private def t1 : List Witness := [
  (0, 0, 0, 0, 5), (0, 12, 4, 1, 3), (0, 0, 1, 1, 5), (1, 7, 1, 1, 5), (0, 12, 5, 2, 0), (0, 12, 5, 2, 1),
  (1, 1, 1, 2, 5), (0, 0, 4, 4, 0), (0, 0, 2, 2, 5), (0, 12, 3, 0, 5), (1, 7, 3, 3, 4), (0, 0, 0, 0, 6),
  (1, 7, 0, 0, 6), (0, 0, 1, 1, 6), (1, 7, 1, 1, 6), (2, 14, 2, 2, 4), (0, 0, 4, 4, 3), (0, 12, 4, 1, 5),
  (0, 0, 3, 3, 5), (0, 0, 2, 2, 6), (0, 12, 3, 0, 6), (0, 12, 6, 3, 1), (1, 17, 6, 1, 3), (0, 0, 4, 4, 4),
  (0, 0, 0, 0, 7)
]

private def t2 : List Witness := [
  (0, 0, 5, 5, 0), (0, 0, 1, 1, 7), (1, 7, 1, 1, 7), (0, 12, 4, 1, 6), (0, 0, 3, 3, 6), (1, 1, 1, 2, 7),
  (2, 10, 0, 2, 6), (0, 0, 2, 2, 7), (0, 12, 3, 0, 7), (0, 0, 5, 5, 3), (1, 7, 5, 5, 3), (0, 12, 6, 3, 4),
  (1, 1, 3, 4, 6), (1, 1, 2, 3, 7), (0, 0, 0, 0, 8), (0, 12, 5, 2, 6), (0, 0, 1, 1, 8), (0, 0, 3, 3, 7),
  (0, 0, 4, 4, 6), (0, 12, 7, 4, 2), (0, 12, 6, 3, 5), (1, 1, 5, 6, 3), (0, 0, 2, 2, 8), (0, 12, 3, 0, 8),
  (0, 12, 7, 4, 3)
]

private def t3 : List Witness := [
  (0, 0, 5, 5, 5), (0, 0, 6, 6, 2), (1, 7, 6, 6, 2), (0, 12, 5, 2, 7), (1, 17, 7, 2, 5), (2, 14, 0, 0, 8),
  (0, 0, 0, 0, 9), (0, 0, 3, 3, 8), (0, 0, 1, 1, 9), (1, 7, 1, 1, 9), (2, 10, 2, 4, 7), (0, 0, 5, 5, 6),
  (1, 1, 1, 2, 9), (0, 0, 6, 6, 4), (0, 0, 2, 2, 9), (0, 12, 3, 0, 9), (1, 1, 4, 5, 7), (2, 2, 2, 6, 6),
  (0, 12, 5, 2, 8), (0, 12, 6, 3, 7), (1, 1, 2, 3, 9), (0, 0, 4, 4, 8), (0, 0, 6, 6, 5), (0, 12, 4, 1, 9),
  (0, 0, 3, 3, 9)
]

private def t4 : List Witness := [
  (0, 0, 0, 0, 10), (0, 12, 7, 4, 6), (0, 0, 1, 1, 10), (1, 7, 1, 1, 10), (2, 10, 4, 6, 6), (0, 12, 8, 5, 4),
  (1, 1, 1, 2, 10), (0, 0, 7, 7, 3), (0, 0, 2, 2, 10), (0, 12, 3, 0, 10), (0, 12, 5, 2, 9), (1, 1, 5, 6, 7),
  (2, 14, 4, 4, 8), (0, 0, 4, 4, 9), (0, 0, 5, 5, 8), (1, 7, 5, 5, 8), (2, 14, 0, 0, 10), (0, 12, 4, 1, 10),
  (0, 0, 3, 3, 10), (1, 7, 3, 3, 10), (2, 10, 0, 2, 10), (0, 0, 0, 0, 11), (1, 7, 0, 0, 11), (0, 0, 1, 1, 11),
  (1, 7, 1, 1, 11)
]

private def t5 : List Witness := [
  (0, 12, 8, 5, 6), (0, 12, 6, 3, 9), (1, 1, 1, 2, 11), (0, 0, 8, 8, 0), (0, 0, 2, 2, 11), (0, 12, 3, 0, 11),
  (0, 0, 5, 5, 9), (0, 0, 4, 4, 10), (0, 12, 9, 6, 4), (0, 0, 7, 7, 6), (1, 1, 2, 3, 11), (0, 0, 6, 6, 8),
  (0, 0, 8, 8, 3), (0, 12, 4, 1, 11), (0, 0, 3, 3, 11), (1, 7, 3, 3, 11), (2, 10, 0, 2, 11), (0, 12, 9, 6, 5),
  (1, 1, 5, 6, 9), (0, 0, 0, 0, 12), (0, 12, 6, 3, 10), (0, 0, 1, 1, 12), (0, 0, 7, 7, 7), (0, 24, 12, 0, 2),
  (0, 12, 10, 7, 0)
]

private def t6 : List Witness := [
  (0, 12, 5, 2, 11)
]

theorem OMA.solution : OMA.R_oeis_a282013_R1_H1_R1_H1_R1.H1 := by
  have hok0 : checkList 0 t0 = true := by decide
  have hlen0 : t0.length = 25 := by decide
  have hok1 : checkList 25 t1 = true := by decide
  have hlen1 : t1.length = 25 := by decide
  have hok2 : checkList 50 t2 = true := by decide
  have hlen2 : t2.length = 25 := by decide
  have hok3 : checkList 75 t3 = true := by decide
  have hlen3 : t3.length = 25 := by decide
  have hok4 : checkList 100 t4 = true := by decide
  have hlen4 : t4.length = 25 := by decide
  have hok5 : checkList 125 t5 = true := by decide
  have hlen5 : t5.length = 25 := by decide
  have hok6 : checkList 150 t6 = true := by decide
  have hlen6 : t6.length = 1 := by decide
  intro n hn
  by_cases hc0 : n ≤ 24
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok0 (n - 0) (by omega)
    have heq : 0 + (n - 0) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  by_cases hc1 : n ≤ 49
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok1 (n - 25) (by omega)
    have heq : 25 + (n - 25) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  by_cases hc2 : n ≤ 74
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok2 (n - 50) (by omega)
    have heq : 50 + (n - 50) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  by_cases hc3 : n ≤ 99
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok3 (n - 75) (by omega)
    have heq : 75 + (n - 75) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  by_cases hc4 : n ≤ 124
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok4 (n - 100) (by omega)
    have heq : 100 + (n - 100) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  by_cases hc5 : n ≤ 149
  · obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok5 (n - 125) (by omega)
    have heq : 125 + (n - 125) = n := by omega
    rw [heq] at hw
    exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
  obtain ⟨⟨rx, r, y, z, u⟩, hw⟩ := checkList_mem hok6 (n - 150) (by omega)
  have heq : 150 + (n - 150) = n := by omega
  rw [heq] at hw
  exact (Set.ncard_pos (finite_P n)).mpr ⟨(rx * rx, y, z, u), P_of_checkOne hw⟩
