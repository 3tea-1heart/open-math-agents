import OMAStatements.S_oeis_a049608
import Mathlib

-- Credit: @hermitokatt (Lean proof with Claude Code)

/-!
Proof of R. J. Mathar's recurrence for A049608 (`a(n) = T(n, n+2)`, A049600).

With `F m j = C(m+3+j, j) C(m, j)`, `a(m+1) = Σ_j F m j` (the terms vanish for `j > m`).
Zeilberger's algorithm gives, with `N = m + 1`,
`N(N+3)(2N+5) F(m, j) - 12(N+1)(N+2)(N+3) F(m+1, j) + (N+1)(N+4)(2N+3) F(m+2, j) = G(j+1) - G(j)`,
`G(j) = -2(N+2)(2N+3)(2N+5) / ((N+1)(N+3)) · j^2 C(N+2+j, j) C(N+1, j)`.
This is checked for each `j ≤ m + 2` as a rational identity, after writing all binomials through
`C(m+3+j, j)` and `C(m+2, j)` (Pascal-type ratio identities from Mathlib). Summing over `j`,
`G` vanishes at both ends, which is the recurrence for `n = m + 3`; `n = 2` is checked directly.
-/

namespace OMA.A049608Proof

open OMA.S_oeis_a049608

/-- The summand of `a (m+1)`: `F m j = C(m+3+j, j) C(m, j)`. -/
def F (m j : ℕ) : ℚ := ((m + 3 + j).choose j : ℚ) * (m.choose j : ℚ)

/-- Zeilberger's certificate (with `N = m + 1`). -/
def G (m j : ℕ) : ℚ := (-2*((m:ℚ)+3)*(2*(m:ℚ)+5)*(2*(m:ℚ)+7)/(((m:ℚ)+4)*((m:ℚ)+2))) * (j : ℚ) ^ 2 * ((m + 3 + j).choose j : ℚ) * ((m + 2).choose j : ℚ)

theorem shift (n j : ℕ) :
    ((n+1+j).choose j : ℚ) = (n+j).choose j * (n+j+1) / (n+1) := by
  rw [eq_div_iff (by positivity), Nat.add_right_comm n 1 j]
  have h := Nat.choose_mul_succ_eq (n+j) j
  rw [show n+j+1-j = n+1 by omega] at h
  exact_mod_cast h.symm

theorem lower (n j : ℕ) :
    (n.choose j : ℚ) = (n+1).choose j * (n+1-j) / (n+1) := by
  rw [eq_div_iff (by positivity)]
  rcases Nat.lt_or_ge (n+1) j with h | h
  · simp [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega : n < j)]
  · have e := Nat.choose_mul_succ_eq n j
    qify [h] at e
    exact e

/-- The telescoping identity, for `j ≤ m + 2`. -/
theorem tele (m j : ℕ) (hj : j ≤ m + 2) :
    ((m:ℚ)+1)*((m:ℚ)+4)*(2*(m:ℚ)+7) * F m j + (-12*((m:ℚ)+2)*((m:ℚ)+3)*((m:ℚ)+4)) * F (m + 1) j + ((m:ℚ)+2)*((m:ℚ)+5)*(2*(m:ℚ)+5) * F (m + 2) j = G m (j + 1) - G m j := by
  have diagon : ((m+3+j+1).choose (j+1) : ℚ) =
      (m+3+j+1) * (m+3+j).choose j / (j+1) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (Nat.add_one_mul_choose_eq (m+3+j) j).symm
  have right : ((m+2).choose (j+1) : ℚ) =
      (m+2).choose j * (m+2-j) / (j+1) := by
    rw [eq_div_iff (by positivity)]
    have e := Nat.choose_succ_right_eq (m+2) j
    qify [hj] at e
    exact e
  unfold F G
  rw [← Nat.add_assoc (m+3) j 1, diagon, right, lower m, lower (m+1),
    shift (m+4), shift (m+3)]
  push_cast
  field_simp
  ring

theorem padded (m N : ℕ) (h : m ≤ N) :
    (a (m+1) : ℚ) = ∑ j ∈ Finset.range (N+1), F m j := by
  induction N, h using Nat.le_induction with
  | base => simp [a, T, F]
  | succ N hn ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [F, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hn)]

/-- The recurrence at `N = m + 1`, summed. -/
theorem sumZ (m : ℕ) :
    ((m:ℚ)+1)*((m:ℚ)+4)*(2*(m:ℚ)+7) * (a (m + 1) : ℚ) + (-12*((m:ℚ)+2)*((m:ℚ)+3)*((m:ℚ)+4)) * (a (m + 2) : ℚ) + ((m:ℚ)+2)*((m:ℚ)+5)*(2*(m:ℚ)+5) * (a (m + 3) : ℚ) = 0 := by
  rw [padded m (m+2) (by omega), padded (m+1) (m+2) (by omega),
    padded (m+2) _ le_rfl, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,
    Finset.sum_congr rfl (fun j hj => tele m j (by rw [Finset.mem_range] at hj; omega)),
    Finset.sum_range_sub]
  unfold G
  rw [Nat.choose_eq_zero_of_lt (show m + 2 < m + 3 by omega)]
  simp

end OMA.A049608Proof

open OMA.S_oeis_a049608 OMA.A049608Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a049608.main := by
  intro n hn
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl : n = 2 := by omega
    decide
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' h3
    qify
    simp only [Nat.reduceSubDiff]
    linear_combination sumZ m
