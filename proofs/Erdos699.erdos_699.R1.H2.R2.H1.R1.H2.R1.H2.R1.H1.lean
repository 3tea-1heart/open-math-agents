import OMAReductions.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos699.erdos_699.R1.H2.R2.H1.R1.H2.R1.H2.R1
-- Credit: @czm111111
-- H1 := ∀ h u j : ℕ, Tall61 h u j → h = 61 → Concl61 h u j

-- Source: https://www.erdosproblems.com/699
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/385556
-- Reuse the proved window criterion and scale lemmas of @sezryo.

open Fin699_60

/-- When the odd part loses a factor of three, n-1 cannot lose one too.
The two resulting windows have k²s at most 54520 and 163526 respectively. -/
private lemma no_61 (u j : ℕ) (hu : Odd u) (hbig : 10^23 < 2^61*u)
    (hj : 3 < j) (hjn : 2*j ≤ 2^61*u)
    (hd1 : u*(2^61*u-1) ∣ 3*j*(2^61*u-j))
    (hd2 : u*(2^61*u-1)*(2^61*u-2) ∣ j*(j-1)*(j-2)) : False := by
  let n := 2^61*u
  have lower : 43369 ≤ u := by omega
  have large : 64 ≤ n := by unfold n; omega
  have four : 4 ∣ n := dvd_mul_of_dvd_left (by decide : 4 ∣ 2^61) u
  have pair := mk_pair (n := n) (c := n-j) hu (dvd_mul_left _ _) hj
    (by unfold n; omega) (by unfold n; omega) hd1 hd2
  have oddPart := scale_core u
  have previous := scale_core (n-1)
  rcases scale_cases u with a | a
  · rw [a, one_mul] at oddPart
    refine big_case (H := 1152921504606846976) (V := 43369) (t := 14456)
      pair ?_ hu large four (by decide) ?_ (by omega) ?_
    · rw [oddPart]; unfold n; ring
    · rcases scale_cases (n-1) with b | b <;> rw [b] <;> omega
    · exact window_ok 233 (by decide) (by decide) (by decide) (by decide +kernel)
  · rw [a] at oddPart
    refine big_case (H := 3458764513820540928) (V := 14457) (t := 14457)
      pair ?_ hu large four (by decide) ?_ (by omega) ?_
    · unfold n
      omega
    · rcases scale_cases (n-1) with b | b
      · rw [b]; omega
      · rw [b] at previous
        unfold n at previous
        omega
    · exact window_ok 404 (by decide) (by decide) (by decide) (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos699_erdos_699_R1_H2_R2_H1_R1_H2_R1_H2_R1.H1 := by
  rintro h u j ⟨_,hu,_,hbig,hj,hjn,hd1,hd2⟩ rfl
  exact (no_61 u j hu hbig hj hjn hd1 hd2).elim
