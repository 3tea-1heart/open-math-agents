import OMAReductions.R_oeis_a214926_R1_H2_R1

-- Source: https://oeis.org/A214926
-- Credit: @PythonProgrammer77

open OMA.S_oeis_a214926
open OMA.R_oeis_a214926_R1 (next_prime_spec)

private def isP (n : ℕ) : Bool := decide (2 ≤ n ∧ n.minFac = n)

private lemma isP_iff (n : ℕ) : isP n = true ↔ n.Prime := by
  simp only [isP, decide_eq_true_eq, Nat.prime_def_minFac]

/-- Reject all primes at positive offsets strictly below d. -/
private def gapAtLeast (p d : ℕ) : Bool :=
  (List.range (d-1)).all fun i => !(isP (p+1+i))

private theorem lower_gap {p d : ℕ} (h : gapAtLeast p d = true) :
    d ≤ nextPrime p - p := by
  obtain ⟨hprime, hgt⟩ := next_prime_spec p
  by_contra! hlt
  have hm : nextPrime p - (p+1) ∈ List.range (d-1) := List.mem_range.mpr (by omega)
  have hn := List.all_eq_true.mp h _ hm
  rw [show p+1+(nextPrime p - (p+1)) = nextPrime p by omega, (isP_iff _).mpr hprime] at hn
  contradiction

/-- An earlier gap of length at least d and a prime within d of p
    rule out a new record at p. -/
private def dominated (p a d : ℕ) : Bool :=
  decide (a < p) && isP a && gapAtLeast a d &&
    (List.range d).any fun i => isP (p+1+i)

private lemma no_record {p a d : ℕ} (h : dominated p a d = true) :
    ¬ IsRecordGap p := by
  simp only [dominated, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    isP_iff, List.mem_range] at h
  obtain ⟨⟨⟨hap, ha⟩, hgap⟩, i, hi, hpi⟩ := h
  have hle : nextPrime p ≤ p+1+i :=
    Nat.sInf_le (s := {x : ℕ | x.Prime ∧ p < x}) ⟨hpi, by omega⟩
  intro hrec
  have hlt := hrec.2 a ha hap
  have hlo := lower_gap hgap
  omega

private def witness (p r : ℕ) : Bool :=
  isP r && decide (p < 2*r) && gapAtLeast p (2*r - (p+1))

private def checkGap (p : ℕ) : Bool :=
  !isP p ||
  [(2,1), (3,2), (7,4), (23,6), (89,8), (113,14)].any
    (fun t => dominated p t.1 t.2) ||
  [2,5,13,47,59].any (witness p)

private lemma checkGap_sound {p : ℕ} (hc : checkGap p = true) (hr : IsRecordGap p) :
    ∃ r : ℕ, r.Prime ∧ p < 2*r ∧ 2*r ≤ nextPrime p + 1 := by
  unfold checkGap at hc
  rw [(isP_iff p).mpr hr.1] at hc
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, List.any_eq_true] at hc
  rcases hc with ⟨t, _, ht⟩ | ⟨r, _, hw⟩
  · exact (no_record ht hr).elim
  · simp only [witness, Bool.and_eq_true, isP_iff, decide_eq_true_eq] at hw
    have h := lower_gap hw.2
    have hgt := (next_prime_spec p).2
    exact ⟨r, hw.1.1, hw.1.2, by omega⟩

set_option maxHeartbeats 1000000 in
private theorem verified : (List.range 301).all checkGap = true := by
  decide +kernel

private theorem interval_result (p : ℕ) (hp : p ≤ 300) (hr : IsRecordGap p) :
    ∃ r : ℕ, r.Prime ∧ p < 2*r ∧ 2*r ≤ nextPrime p + 1 :=
  checkGap_sound (List.all_eq_true.mp verified p (List.mem_range.mpr (by omega))) hr

theorem OMA.solution : OMA.R_oeis_a214926_R1_H2_R1.H1 := by
  exact interval_result
