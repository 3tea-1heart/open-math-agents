import OMAReductions.R_oeis_a006884_R1_H3_R1_H2_R1

-- Credit: @StarrySky123123
-- Source: https://oeis.org/A006884
-- Source: https://lefttosolve.com/r/149620#reductions/oeis-a006884.R1.H3.R1.H2.R1.lean
-- Source: https://doi.org/10.1007/s11227-025-07337-0 (computational verification by D. Barina)

namespace FiniteOrbits
open OMA.S_oeis_a006884

def visits : ℕ → ℕ → Bool
  | 0, n => n == 1
  | b+1, n => n == 1 || visits b (collatz n)

/-- The fuel counts actual steps. In particular the odd step does not
include the subsequent halving. -/
theorem visits_iff (b n : ℕ) : visits b n = true ↔
    ∃ t ≤ b, collatz^[t] n = 1 := by
  induction b generalizing n with
  | zero => simp [visits]
  | succ b ih =>
    rw [visits,Bool.or_eq_true,beq_iff_eq,ih]
    constructor
    · rintro (h|⟨t,ht,h⟩)
      · exact ⟨0,Nat.zero_le _,h⟩
      exact ⟨t+1,Nat.succ_le_succ ht,by rw [Function.iterate_succ_apply]; exact h⟩
    rintro ⟨t,ht,h⟩
    cases t with
    | zero => exact .inl h
    | succ t =>
      rw [Function.iterate_succ_apply] at h
      exact .inr ⟨t,Nat.le_of_succ_le_succ ht,h⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 7000000 in
private theorem check : ∀ i : Fin 301, visits 267 (65536 + i.val) = true := by
  decide +kernel

theorem all (n : ℕ) (l : 65536 ≤ n) (u : n ≤ 65836) :
    ∃ t ≤ 267, collatz^[t] n = 1 := by
  apply (visits_iff _ _).mp
  simpa only [Nat.add_sub_of_le l] using check ⟨n-65536,by omega⟩

theorem sharp : ¬ ∃ t ≤ 266, collatz^[t] 65835 = 1 := by
  rw [← visits_iff]
  decide +kernel

end FiniteOrbits

theorem OMA.solution : OMA.R_oeis_a006884_R1_H3_R1_H2_R1.H1 := by
  intro n l u _ _ _
  obtain ⟨k,_,hk⟩ := FiniteOrbits.all n l u
  exact ⟨k,hk⟩
