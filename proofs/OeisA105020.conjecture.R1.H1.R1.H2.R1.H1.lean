import OMAReductions.R_OeisA105020_conjecture_R1_H1_R1_H2_R1
open List (range')

-- Credit: @qwe75983

/-!
It suffices to find a pair of primes for each total, independently of the
given decomposition. The larger prime is at least half the total, whereas
the least factor of the given semiprime is at most half that semiprime.
-/

namespace PrimePair105020

private def candidates : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 31, 41, 47, 73]

private def covered (m : ℕ) : Bool :=
  candidates.any fun r => decide ((2 ≤ r ∧ r.minFac = r) ∧ r ≤ 4*m-r ∧ (2 ≤ 4*m-r ∧ (4*m-r).minFac = 4*m-r))

private theorem part (s len : ℕ) (ok : (range' s len).all covered = true)
    (n : ℕ) (high : n < s + len) (low : s ≤ n := by omega) : covered n = true :=
  List.all_eq_true.mp ok n (List.mem_range'.2 ⟨n-s, by omega, by simp; omega⟩)

theorem ckd1 (ν0 : _) (h : (range' ν0 30).all covered = true := by decide +kernel) :
    (range' ν0 30).all covered = true := h

private def c0 := ckd1 1
private def c1 := ckd1 31
private def c2 := ckd1 61
private def c3 := ckd1 91
private def c4 := ckd1 121
private def c5 := ckd1 151
private def c6 := ckd1 181
private def c7 := ckd1 211
private def c8 := ckd1 241
private def c9 := ckd1 271

private theorem range_ok (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 300) : covered n = true := by
  by_cases h0 : n < 31
  · exact part 1 30 c0 n h0
  by_cases h1 : n < 61
  · exact part 31 30 c1 n h1
  by_cases h2 : n < 91
  · exact part 61 30 c2 n h2
  by_cases h3 : n < 121
  · exact part 91 30 c3 n h3
  by_cases h4 : n < 151
  · exact part 121 30 c4 n h4
  by_cases h5 : n < 181
  · exact part 151 30 c5 n h5
  by_cases h6 : n < 211
  · exact part 181 30 c6 n h6
  by_cases h7 : n < 241
  · exact part 211 30 c7 n h7
  by_cases h8 : n < 271
  · exact part 241 30 c8 n h8
  exact part 271 30 c9 n (by omega)



theorem pair (m : ℕ) (hm : 0 < m) (hu : m ≤ 300) :
    ∃ r s : ℕ, r.Prime ∧ r ≤ s ∧ s.Prime ∧ r + s = 4*m := by
  have ok := range_ok m hm hu
  unfold covered at ok
  obtain ⟨r, _, hr⟩ := List.any_eq_true.mp ok
  obtain ⟨hp, hle, hs⟩ := of_decide_eq_true hr
  exact ⟨r, 4*m-r, Nat.prime_def_minFac.2 hp, hle, Nat.prime_def_minFac.2 hs, by omega⟩

end PrimePair105020

theorem OMA.solution : OMA.R_OeisA105020_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro m p q hu hp hle hq he
  have htwo := hp.two_le
  have hnp : ¬q.Prime := by
    intro h
    have h1 := h.isAlmostPrime_one.2
    exact absurd (h1.symm.trans hq.2) (by decide)
  have small : 2 * q.minFac ≤ q := by
    have h := (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    exact le_trans (by rw [sq]; exact Nat.mul_le_mul_right _ h)
      (Nat.minFac_sq_le_self (by omega) hnp)
  obtain ⟨r, s, hr, hrs, hs, hsum⟩ := PrimePair105020.pair m (by omega) hu
  exact ⟨r, s, hr, hrs, Or.inl hs, hsum, by rw [hs.minFac_eq]; omega⟩
