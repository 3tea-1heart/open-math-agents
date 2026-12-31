import OMAStatements.S_oeis_a071285_c2

open OMA.S_oeis_a071285_c2
open Finset

private def coeffs : List ℕ :=
  [0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 3, 2, 3, 4, 2, 4, 5, 3, 1, 4, 3, 2, 3, 2, 1, 2, 1, 1, 1]

private theorem p2 (i : ℕ) : peirce 2 i = expandStream 1 (peirce 1) i := rfl
private theorem p3 (i : ℕ) : peirce 3 i = expandStream 2 (peirce 2) i := rfl
private theorem p4 (i : ℕ) : peirce 4 i = expandStream 3 (peirce 3) i := rfl
private theorem p5 (i : ℕ) : peirce 5 i = expandStream 4 (peirce 4) i := rfl
private theorem p1 (i : ℕ) : peirce 1 i =
    (if i % 2 = 0 then Symbol.frac (i / 2) 1 else Symbol.sep) := rfl

private theorem stream_block (q r : ℕ) (hr : r < 15) :
    numeratorAt 5 (15 * q + r) =
      coeffs[r]! * (q + 1) + coeffs[r + 15]! * q := by
  interval_cases r
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 0) = (30 * q + 0) by omega]
    rw [show peirce 5 (30 * q + 0) = peirce 4 (20 * q + 0) by
      simp only [p5, expandStream]
      rw [show (30 * q + 0) / 6 = (5 * q + 0) by omega, show (30 * q + 0) % 6 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 0) = peirce 3 (12 * q + 0) by
      simp only [p4, expandStream]
      rw [show (20 * q + 0) / 5 = (4 * q + 0) by omega, show (20 * q + 0) % 5 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 3 (12 * q + 0) = peirce 2 (6 * q + 0) by
      simp only [p3, expandStream]
      rw [show (12 * q + 0) / 4 = (3 * q + 0) by omega, show (12 * q + 0) % 4 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 2 (6 * q + 0) = Symbol.frac (2 * q + 0) 2 by
      simp only [p2, expandStream]
      rw [show (6 * q + 0) / 3 = (2 * q + 0) by omega, show (6 * q + 0) % 3 = 0 by omega]
      rw [show (((2 * q + 0) + 1) * 1) % 2 = 1 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 1) = (30 * q + 2) by omega]
    rw [show peirce 5 (30 * q + 2) = peirce 4 (20 * q + 2) by
      simp only [p5, expandStream]
      rw [show (30 * q + 2) / 6 = (5 * q + 0) by omega, show (30 * q + 2) % 6 = 2 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 2) = Symbol.frac (4 * q + 0) 4 by
      simp only [p4, expandStream]
      rw [show (20 * q + 2) / 5 = (4 * q + 0) by omega, show (20 * q + 2) % 5 = 2 by omega]
      rw [show (((4 * q + 0) + 1) * 3) % 2 = 1 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 2) = (30 * q + 4) by omega]
    rw [show peirce 5 (30 * q + 4) = Symbol.frac (5 * q + 0) 5 by
      simp only [p5, expandStream]
      rw [show (30 * q + 4) / 6 = (5 * q + 0) by omega, show (30 * q + 4) % 6 = 4 by omega]
      rw [show (((5 * q + 0) + 1) * 4) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 3) = (30 * q + 6) by omega]
    rw [show peirce 5 (30 * q + 6) = peirce 4 (20 * q + 4) by
      simp only [p5, expandStream]
      rw [show (30 * q + 6) / 6 = (5 * q + 1) by omega, show (30 * q + 6) % 6 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 4) = peirce 3 (12 * q + 2) by
      simp only [p4, expandStream]
      rw [show (20 * q + 4) / 5 = (4 * q + 0) by omega, show (20 * q + 4) % 5 = 4 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 3 (12 * q + 2) = Symbol.frac (3 * q + 0) 3 by
      simp only [p3, expandStream]
      rw [show (12 * q + 2) / 4 = (3 * q + 0) by omega, show (12 * q + 2) % 4 = 2 by omega]
      rw [show (((3 * q + 0) + 1) * 2) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 4) = (30 * q + 8) by omega]
    rw [show peirce 5 (30 * q + 8) = peirce 4 (20 * q + 6) by
      simp only [p5, expandStream]
      rw [show (30 * q + 8) / 6 = (5 * q + 1) by omega, show (30 * q + 8) % 6 = 2 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 6) = peirce 3 (12 * q + 4) by
      simp only [p4, expandStream]
      rw [show (20 * q + 6) / 5 = (4 * q + 1) by omega, show (20 * q + 6) % 5 = 1 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 3 (12 * q + 4) = peirce 2 (6 * q + 2) by
      simp only [p3, expandStream]
      rw [show (12 * q + 4) / 4 = (3 * q + 1) by omega, show (12 * q + 4) % 4 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 2 (6 * q + 2) = peirce 1 (2 * q + 0) by
      simp only [p2, expandStream]
      rw [show (6 * q + 2) / 3 = (2 * q + 0) by omega, show (6 * q + 2) % 3 = 2 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 1 (2 * q + 0) = Symbol.frac (1 * q + 0) 1 by
      rw [p1, if_pos (show (2 * q + 0) % 2 = 0 by omega)]
      congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 5) = (30 * q + 10) by omega]
    rw [show peirce 5 (30 * q + 10) = Symbol.frac (5 * q + 1) 5 by
      simp only [p5, expandStream]
      rw [show (30 * q + 10) / 6 = (5 * q + 1) by omega, show (30 * q + 10) % 6 = 4 by omega]
      rw [show (((5 * q + 1) + 1) * 4) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 6) = (30 * q + 12) by omega]
    rw [show peirce 5 (30 * q + 12) = peirce 4 (20 * q + 8) by
      simp only [p5, expandStream]
      rw [show (30 * q + 12) / 6 = (5 * q + 2) by omega, show (30 * q + 12) % 6 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 8) = Symbol.frac (4 * q + 1) 4 by
      simp only [p4, expandStream]
      rw [show (20 * q + 8) / 5 = (4 * q + 1) by omega, show (20 * q + 8) % 5 = 3 by omega]
      rw [show (((4 * q + 1) + 1) * 3) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 7) = (30 * q + 14) by omega]
    rw [show peirce 5 (30 * q + 14) = peirce 4 (20 * q + 10) by
      simp only [p5, expandStream]
      rw [show (30 * q + 14) / 6 = (5 * q + 2) by omega, show (30 * q + 14) % 6 = 2 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 10) = peirce 3 (12 * q + 6) by
      simp only [p4, expandStream]
      rw [show (20 * q + 10) / 5 = (4 * q + 2) by omega, show (20 * q + 10) % 5 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 3 (12 * q + 6) = Symbol.frac (3 * q + 1) 3 by
      simp only [p3, expandStream]
      rw [show (12 * q + 6) / 4 = (3 * q + 1) by omega, show (12 * q + 6) % 4 = 2 by omega]
      rw [show (((3 * q + 1) + 1) * 2) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 8) = (30 * q + 16) by omega]
    rw [show peirce 5 (30 * q + 16) = Symbol.frac (5 * q + 2) 5 by
      simp only [p5, expandStream]
      rw [show (30 * q + 16) / 6 = (5 * q + 2) by omega, show (30 * q + 16) % 6 = 4 by omega]
      rw [show (((5 * q + 2) + 1) * 4) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 9) = (30 * q + 18) by omega]
    rw [show peirce 5 (30 * q + 18) = peirce 4 (20 * q + 12) by
      simp only [p5, expandStream]
      rw [show (30 * q + 18) / 6 = (5 * q + 3) by omega, show (30 * q + 18) % 6 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 12) = Symbol.frac (4 * q + 2) 4 by
      simp only [p4, expandStream]
      rw [show (20 * q + 12) / 5 = (4 * q + 2) by omega, show (20 * q + 12) % 5 = 2 by omega]
      rw [show (((4 * q + 2) + 1) * 3) % 2 = 1 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 10) = (30 * q + 20) by omega]
    rw [show peirce 5 (30 * q + 20) = peirce 4 (20 * q + 14) by
      simp only [p5, expandStream]
      rw [show (30 * q + 20) / 6 = (5 * q + 3) by omega, show (30 * q + 20) % 6 = 2 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 14) = peirce 3 (12 * q + 8) by
      simp only [p4, expandStream]
      rw [show (20 * q + 14) / 5 = (4 * q + 2) by omega, show (20 * q + 14) % 5 = 4 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 3 (12 * q + 8) = peirce 2 (6 * q + 4) by
      simp only [p3, expandStream]
      rw [show (12 * q + 8) / 4 = (3 * q + 2) by omega, show (12 * q + 8) % 4 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 2 (6 * q + 4) = Symbol.frac (2 * q + 1) 2 by
      simp only [p2, expandStream]
      rw [show (6 * q + 4) / 3 = (2 * q + 1) by omega, show (6 * q + 4) % 3 = 1 by omega]
      rw [show (((2 * q + 1) + 1) * 1) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 11) = (30 * q + 22) by omega]
    rw [show peirce 5 (30 * q + 22) = Symbol.frac (5 * q + 3) 5 by
      simp only [p5, expandStream]
      rw [show (30 * q + 22) / 6 = (5 * q + 3) by omega, show (30 * q + 22) % 6 = 4 by omega]
      rw [show (((5 * q + 3) + 1) * 4) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 12) = (30 * q + 24) by omega]
    rw [show peirce 5 (30 * q + 24) = peirce 4 (20 * q + 16) by
      simp only [p5, expandStream]
      rw [show (30 * q + 24) / 6 = (5 * q + 4) by omega, show (30 * q + 24) % 6 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 16) = peirce 3 (12 * q + 10) by
      simp only [p4, expandStream]
      rw [show (20 * q + 16) / 5 = (4 * q + 3) by omega, show (20 * q + 16) % 5 = 1 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 3 (12 * q + 10) = Symbol.frac (3 * q + 2) 3 by
      simp only [p3, expandStream]
      rw [show (12 * q + 10) / 4 = (3 * q + 2) by omega, show (12 * q + 10) % 4 = 2 by omega]
      rw [show (((3 * q + 2) + 1) * 2) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 13) = (30 * q + 26) by omega]
    rw [show peirce 5 (30 * q + 26) = peirce 4 (20 * q + 18) by
      simp only [p5, expandStream]
      rw [show (30 * q + 26) / 6 = (5 * q + 4) by omega, show (30 * q + 26) % 6 = 2 by omega]
      norm_num <;> congr 1 <;> omega]
    rw [show peirce 4 (20 * q + 18) = Symbol.frac (4 * q + 3) 4 by
      simp only [p4, expandStream]
      rw [show (20 * q + 18) / 5 = (4 * q + 3) by omega, show (20 * q + 18) % 5 = 3 by omega]
      rw [show (((4 * q + 3) + 1) * 3) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega
  · simp only [numeratorAt]
    rw [show 2 * (15 * q + 14) = (30 * q + 28) by omega]
    rw [show peirce 5 (30 * q + 28) = Symbol.frac (5 * q + 4) 5 by
      simp only [p5, expandStream]
      rw [show (30 * q + 28) / 6 = (5 * q + 4) by omega, show (30 * q + 28) % 6 = 4 by omega]
      rw [show (((5 * q + 4) + 1) * 4) % 2 = 0 by omega]
      norm_num <;> congr 1 <;> omega]
    simp [coeffs] <;> omega

private theorem gf_block (q r : ℕ) (hr : r < 15) :
    gfCoeff 15 coeffs (15 * q + r) =
      coeffs[r]! * (q + 1) + coeffs[r + 15]! * q := by
  let i := 15 * q + r
  let f := fun k : ℕ => coeffs[k]! *
    (if (i - k) % 15 = 0 then (i - k) / 15 + 1 else 0)
  have h (k : ℕ) (hk : k ∈ range (i + 1)) (h₁ : k ≠ r) (h₂ : k ≠ r + 15) :
      f k = 0 := by
    have hki : k ≤ i := by simpa using hk
    by_cases h30 : k < 30
    · have hmod : (i - k) % 15 ≠ 0 := by dsimp [i] at *; omega
      simp [f, hmod]
    · have hz : coeffs[k]! = 0 := by
        rw [getElem!_neg]
        · rfl
        · change ¬ k < 30
          exact h30
      change coeffs[k]! * _ = 0
      rw [hz, zero_mul]
  have hsub (s : Finset ℕ) (hs : s ⊆ range (i + 1))
      (hzero : ∀ k ∈ range (i + 1), k ∉ s → f k = 0) :
      ∑ k ∈ range (i + 1), f k = ∑ k ∈ s, f k :=
    (sum_subset hs hzero).symm
  change ∑ k ∈ range (i + 1), f k = _
  have hfirst : f r = coeffs[r]! * (q + 1) := by
    have he : i - r = 15 * q := by dsimp [i]; omega
    simp [f, he, Nat.mul_comm 15]
  cases q with
  | zero =>
      rw [hsub {r}]
      · simp [hfirst]
      · intro k hk
        have : k = r := by simpa using hk
        subst k
        simp [i]
      · intro k hk hn
        apply h k hk (by simpa using hn)
        have : k ≤ r := by simpa [i] using hk
        omega
  | succ q =>
      have hsecond : f (r + 15) = coeffs[r + 15]! * (q + 1) := by
        have he : i - (r + 15) = 15 * q := by dsimp [i]; omega
        simp [f, he, Nat.mul_comm 15]
      have hne : r ≠ r + 15 := by omega
      rw [hsub {r, r + 15}, sum_insert, sum_singleton, hfirst, hsecond]
      · simpa using hne
      · intro k hk
        simp only [mem_insert, mem_singleton] at hk
        simp only [mem_range]
        dsimp [i]
        omega
      · intro k hk hn
        simp only [mem_insert, mem_singleton, not_or] at hn
        exact h k hk hn.1 hn.2

theorem OMA.solution : type_of% @OMA.S_oeis_a071285_c2.main := by
  have hb (q r : ℕ) (hr : r < 15) :
      (numeratorAt 5 (15 * q + r) : ℤ) =
        (coeffs[r]! : ℤ) * (q + 1) + (coeffs[r + 15]! : ℤ) * q := by
    rw [stream_block q r hr]
    push_cast
    ring
  constructor
  · intro i
    let q := i / 15
    let r := i % 15
    have hr : r < 15 := Nat.mod_lt _ (by decide)
    have e0 : i = 15 * q + r := by dsimp [q, r]; omega
    have e1 : i + 15 = 15 * (q + 1) + r := by omega
    have e2 : i + 30 = 15 * (q + 2) + r := by omega
    rw [e2, e1, e0, hb, hb, hb] <;> try exact hr
    push_cast
    ring
  · intro i
    let q := i / 15
    let r := i % 15
    have hr : r < 15 := Nat.mod_lt _ (by decide)
    have he : i = 15 * q + r := by dsimp [q, r]; omega
    change numeratorAt 5 i = gfCoeff 15 coeffs i
    rw [he, stream_block q r hr, gf_block q r hr]
