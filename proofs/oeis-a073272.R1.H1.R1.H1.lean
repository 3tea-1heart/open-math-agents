import OMAReductions.R_oeis_a073272_R1_H1_R1

-- Source: https://oeis.org/A073272
-- Credit: @PythonProgrammer77

open OMA.S_oeis_a073272

/-- Compute the primes strictly below B in their natural order. -/
private def primesBelow (B : ℕ) : List ℕ :=
  (List.range B).filter fun p => decide (2 ≤ p ∧ p.minFac = p)

private theorem enumeration (B : ℕ) :
    primesBelow B = (List.range (Nat.count Nat.Prime B)).map (Nat.nth Nat.Prime) := by
  induction B with
  | zero => simp [primesBelow]
  | succ b ih =>
    unfold primesBelow at ih ⊢
    rw [List.range_succ, List.filter_append, ih, Nat.count_succ]
    by_cases hb : b.Prime
    · rw [if_pos hb, List.range_succ, List.map_append]
      simp [Nat.prime_def_minFac.mp hb, Nat.nth_count hb]
    · rw [if_neg hb]
      simp [mt Nat.prime_def_minFac.mpr hb]

private def term (n : ℕ) : ℕ := ((primesBelow 2000)[n-1]?).getD 0

private theorem enough : 302 ≤ (primesBelow 2000).length := by
  decide +kernel

private theorem term_eq {n : ℕ} (hn : n ≤ 302) : term n = prime1 n := by
  have h := enough
  rw [enumeration, List.length_map, List.length_range] at h
  have i : n - 1 < (List.range (Nat.count Nat.Prime 2000)).length := by
    rw [List.length_range]
    omega
  unfold term prime1
  rw [enumeration, List.getElem?_map, List.getElem?_eq_getElem i, List.getElem_range]
  rfl

private def gapTest (n : ℕ) : Bool :=
  let g := term (n+1) - term n
  let h := term (n+2) - term (n+1)
  decide (n ≠ 3 → n ≠ 8 → h = g + 2 → g*h ≤ term (n+1))

set_option maxHeartbeats 2000000 in
private theorem test_all : (List.range 301).all gapTest = true := by
  decide +kernel

private theorem gap_bound (n : ℕ) (hn : n ≤ 300) (_ : n ≥ 1) (h3 : n ≠ 3) (h8 : n ≠ 8) :
    prime1 (n + 2) - prime1 (n + 1) = prime1 (n + 1) - prime1 n + 2 →
    (prime1 (n + 1) - prime1 n) * (prime1 (n + 2) - prime1 (n + 1)) ≤ prime1 (n + 1) := by
  have hh := List.all_eq_true.mp test_all n (List.mem_range.mpr (by omega))
  simp only [gapTest, decide_eq_true_eq] at hh
  rw [term_eq (n := n) (by omega), term_eq (n := n+1) (by omega),
    term_eq (n := n+2) (by omega)] at hh
  exact hh h3 h8

theorem OMA.solution : OMA.R_oeis_a073272_R1_H1_R1.H1 := by
  exact gap_bound
