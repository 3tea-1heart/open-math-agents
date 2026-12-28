import OMAReductions.R_mo_487119_R1_H2_R1_H2_R3_H2_R1

-- Source: https://mathoverflow.net/questions/487119
-- Credit: @damred

private def walk (n : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ) 1 (fun _ x => x + 1 + Nat.gcd x n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_mo_487119_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro n q r hn ho _ hq hl _ _ _ _ _ hfix
  have h : 0 < n := by omega
  have cover : ∀ i ∈ List.range 301, i % 2 = 1 → i.minFac < i →
      ∃ j ∈ [10, 7, 27, 13, 24, 31, 4], j < i - 1 ∧
        Nat.gcd (2*i - 1 + walk i j) (2*j + 1) ≠ 1 := by
    decide +kernel
  obtain ⟨j, _, hj, bad⟩ := cover n (List.mem_range.mpr (by omega)) ho
    (hl.trans_le (Nat.le_of_dvd h hq))
  exact bad (OMA.R_mo_487119_R1_H2_R1_H2_R3.walk_coprime
    (n := n) (j := j) (walk n) rfl (fun _ => rfl) h hfix hj)
