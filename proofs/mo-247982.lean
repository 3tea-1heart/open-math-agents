import OMAStatements.S_mo_247982
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_247982.main := by
  intro p hp
  dsimp only
  split_ifs with h2
  · subst h2
    refine ⟨⟨⟨by norm_num, 3, by norm_num, by norm_num, by norm_num⟩, ?_⟩,
      3, by norm_num, le_refl _, by norm_num, by norm_num⟩
    rintro k ⟨hk, d, hd1, hd2, hdvd⟩
    by_contra hlt
    push Not at hlt
    interval_cases k
    · interval_cases d <;> norm_num at hdvd
    · interval_cases d <;> norm_num at hdvd
  · have hp3 : 3 ≤ p := by have := hp.two_le; omega
    have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h2
    refine ⟨⟨⟨by norm_num, 2, by norm_num, by rw [pow_one]; omega, by rw [pow_one]; omega⟩,
      fun k hk => hk.1⟩, 2, by norm_num, by norm_num, by rw [pow_one]; omega,
      by rw [pow_one]; omega⟩
