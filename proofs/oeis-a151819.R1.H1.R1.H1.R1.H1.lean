import OMAReductions.R_oeis_a151819_R1_H1_R1_H1_R1

-- Step oeis-a151819.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a151819.R1.H1.R1.H1.R1
-- Credit: @orangesonly
-- H1 := ∀ m : ℕ, 512 ≤ m →     16*(2*m+1)^4*((2*m).factorial+1) < m.factorial^4

-- Polynomial growth comparison: for m ≥ 9 the ratio of consecutive left sides
-- is at most the ratio (m+1)^4 of consecutive right sides.
private theorem a151819_poly (m : ℕ) (hm : 9 ≤ m) :
    (2*m+3)^4*((2*m+2)*(2*m+1)) ≤ (2*m+1)^4*(m+1)^4 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 9 := ⟨m - 9, by omega⟩
  exact Nat.le.intro (k := 16*k^8 + 1248*k^7 + 42520*k^6 + 826296*k^5 + 10014769*k^4
      + 77494776*k^3 + 373741892*k^2 + 1026681042*k + 1229307220) (by ring)

private theorem a151819_key (m : ℕ) (hm : 9 ≤ m) :
    16*(2*m+1)^4*((2*m).factorial+1) < m.factorial^4 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ m hm ih =>
    have h1 : (2*(m+1)).factorial = (2*m+2)*(2*m+1)*(2*m).factorial := by
      rw [show 2*(m+1) = (2*m+1)+1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [h1, Nat.factorial_succ]
    set A := (2*m).factorial
    set G := m.factorial
    have hP := a151819_poly m hm
    have hpos : 0 < (2*m+1)^4 := by positivity
    apply Nat.lt_of_mul_lt_mul_left (a := (2*m+1)^4)
    calc (2*m+1)^4 * (16*(2*(m+1)+1)^4*((2*m+2)*(2*m+1)*A+1))
        ≤ (2*m+1)^4 * (16*(2*m+3)^4*((2*m+2)*(2*m+1)*(A+1))) := by
          apply Nat.mul_le_mul_left
          rw [show 2*(m+1)+1 = 2*m+3 by ring]
          apply Nat.mul_le_mul_left
          nlinarith
      _ = ((2*m+3)^4*((2*m+2)*(2*m+1))) * (16*(2*m+1)^4*(A+1)) := by ring
      _ < ((2*m+3)^4*((2*m+2)*(2*m+1))) * G^4 := by
          apply Nat.mul_lt_mul_of_pos_left ih
          positivity
      _ ≤ ((2*m+1)^4*(m+1)^4) * G^4 := Nat.mul_le_mul_right _ hP
      _ = (2*m+1)^4 * ((m+1)*G)^4 := by ring

theorem OMA.solution : OMA.R_oeis_a151819_R1_H1_R1_H1_R1.H1 := by
  intro m hm
  exact a151819_key m (by omega)
