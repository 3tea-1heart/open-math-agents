import OMAReductions.R_oeis_a087717_R5_H2_R1

-- Step oeis-a087717.R5.H2.R1.H1: hypothesis H1 of reduction oeis-a087717.R5.H2.R1
-- Credit: @seionwon

open OMA.S_oeis_a087717

private lemma only_19_or_79 :
    (List.range 301).all (fun p =>
      !(Nat.beq (p % 4) 3 && decide p.Prime && decide (2 * p - 1).Prime && decide (4 * p - 3).Prime)
        || Nat.beq p 19 || Nat.beq p 79) = true := by
  decide +kernel

private lemma minFac_eq_of_lt {n p : ℕ} (hp : p.Prime) (hd : p ∣ n)
    (hsmall : ∀ q, q < p → q.Prime → ¬ q ∣ n) : n.minFac = p := by
  have hne : n ≠ 1 := by
    rintro rfl
    exact hp.not_dvd_one hd
  have hq : n.minFac.Prime := Nat.minFac_prime hne
  have hqd : n.minFac ∣ n := Nat.minFac_dvd n
  have hle : n.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le hd
  by_contra hne'
  exact hsmall n.minFac (lt_of_le_of_ne hle hne') hq hqd

private lemma step_79_8 : (step^[8]) 79 = 3 := by
  have h1 : step 79 = 157 := by unfold step; rw [if_pos (Or.inr (by norm_num))]
  have h2 : step 157 = 313 := by unfold step; rw [if_pos (Or.inr (by norm_num))]
  have h3 : step 313 = 625 := by unfold step; rw [if_pos (Or.inr (by norm_num))]
  have hmf625 : (625 : ℕ).minFac = 5 :=
    minFac_eq_of_lt (by norm_num) (by norm_num) (by
      intro q hq hqp; interval_cases q <;> first | decide | exact absurd hqp (by decide))
  have hmf125 : (125 : ℕ).minFac = 5 :=
    minFac_eq_of_lt (by norm_num) (by norm_num) (by
      intro q hq hqp; interval_cases q <;> first | decide | exact absurd hqp (by decide))
  have hmf25 : (25 : ℕ).minFac = 5 :=
    minFac_eq_of_lt (by norm_num) (by norm_num) (by
      intro q hq hqp; interval_cases q <;> first | decide | exact absurd hqp (by decide))
  have hmf9 : (9 : ℕ).minFac = 3 :=
    minFac_eq_of_lt (by norm_num) (by norm_num) (by
      intro q hq hqp; interval_cases q <;> first | decide | exact absurd hqp (by decide))
  have h4 : step 625 = 125 := by unfold step; rw [if_neg (by norm_num), hmf625]
  have h5 : step 125 = 25 := by unfold step; rw [if_neg (by norm_num), hmf125]
  have h6 : step 25 = 5 := by unfold step; rw [if_neg (by norm_num), hmf25]
  have h7 : step 5 = 9 := by unfold step; rw [if_pos (Or.inr (by norm_num))]
  have h8 : step 9 = 3 := by unfold step; rw [if_neg (by norm_num), hmf9]
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [h1, h2, h3, h4, h5, h6, h7, h8]

theorem OMA.solution : OMA.R_oeis_a087717_R5_H2_R1.H1 := by
  intro p hle hp h2p h4p hmod _ _
  have h := List.all_eq_true.mp only_19_or_79 p (List.mem_range.mpr (by omega))
  simp [hmod, hp, h2p, h4p] at h
  rcases h with rfl | rfl
  · exact ⟨0, Or.inr rfl⟩
  · exact ⟨8, Or.inl step_79_8⟩
