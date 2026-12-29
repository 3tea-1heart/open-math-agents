import OMAReductions.R_oeis_a261304_R1_H2_R1_H2_R1

-- Step oeis-a261304.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a261304.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://lefttosolve.com/r/156507
-- Recurrence and initial value from the first reduction by way of the import.
open OMA.S_oeis_a261304 (a)
open OMA.R_oeis_a261304_R1 (recurrence a_one)

-- Between the exceptional steps the sequence decreases by one.
private def profile (n : ℕ) : ℕ :=
  (if n ≤ 2 then 2 else if n ≤ 14 then 14 else if n ≤ 22 then 74
    else if n ≤ 62 then 62 else if n ≤ 314 then 314 else 1574) - n

private def checkAt (n : ℕ) : Prop :=
  profile (n+1) = Int.natAbs ((profile n : ℤ) - (Nat.gcd (profile n) (4*n+3) : ℤ)) ∧
  (315 ≤ n → Nat.gcd (profile n) (4*n+3) = 1)

private instance (n : ℕ) : Decidable (checkAt n) := by unfold checkAt; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem certificate : ∀ i j : Fin 40, 40 * i.val + j.val < 1573 →
    checkAt (40 * i.val + j.val + 1) := by
  decide +kernel

private theorem checked (n : ℕ) (lo : 1 ≤ n) (hi : n < 1574) : checkAt n := by
  have h := certificate ⟨(n-1)/40, by omega⟩ ⟨(n-1)%40, by omega⟩
  dsimp only at h
  have e : 40 * ((n-1)/40) + (n-1)%40 + 1 = n := by omega
  rw [e] at h
  exact h (by omega)

private theorem profile_eq (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 1574) : a n = profile n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      exact a_one
    rw [recurrence n (by omega), ih (by omega) (by omega)]
    exact (checked n (by omega) hi).1.symm

theorem OMA.solution : OMA.R_oeis_a261304_R1_H2_R1_H2_R1.H1 := by
  intro s n hlo hhi _ hsn hz hpos hg _
  rw [profile_eq s (by omega) (by omega)] at hz
  simp only [profile, if_neg (show ¬s ≤ 2 by omega), if_neg (show ¬s ≤ 14 by omega),
    if_neg (show ¬s ≤ 22 by omega), if_neg (show ¬s ≤ 62 by omega)] at hz
  have hs : s = 314 := by split at hz <;> omega
  have hn : n < 1574 := by
    by_contra! h
    have ht := hpos 1574 (by omega) h
    rw [profile_eq 1574 (by decide) (by decide)] at ht
    exact (by decide : ¬ 0 < profile 1574) ht
  rw [profile_eq n (by omega) (by omega), (checked n (by omega) hn).2 (by omega)] at hg
  exact False.elim (lt_irrefl _ hg)
