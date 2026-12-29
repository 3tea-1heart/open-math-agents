import OMAReductions.R_oeis_a363295_R1_H2_R1

open OMA.S_oeis_a363295

private def checkAll : Bool :=
  (List.range 301).all fun n =>
    if n % 4 == 0 && !(n % 60 == 0 && Nat.gcd 60 (n / 60) == 1) then
      (∑ d ∈ unitaryDivisors n, d) ≤ 2 * n
    else true

private lemma checkAll_ok : checkAll = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a363295_R1_H2_R1.H1 := by
  intro n hle h4 hnou hweird
  have hno60 : ¬ (n % 60 = 0 ∧ Nat.gcd 60 (n / 60) = 1) := by
    rintro ⟨hmod, hgcd⟩
    exact hnou ⟨60, by decide, Nat.dvd_of_mod_eq_zero hmod, hgcd⟩
  have hb60 : (n % 60 == 0 && Nat.gcd 60 (n / 60) == 1) = false := by
    cases h : (n % 60 == 0 && Nat.gcd 60 (n / 60) == 1)
    · rfl
    · exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hno60 h
  have h := List.all_eq_true.mp checkAll_ok n (List.mem_range.mpr (by omega))
  simp only [h4, hb60, beq_self_eq_true, Bool.not_false, Bool.and_self, ↓reduceIte,
    decide_eq_true_eq] at h
  have hab := hweird.1
  omega
