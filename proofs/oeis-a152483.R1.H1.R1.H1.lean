import OMAReductions.R_oeis_a152483_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a152483_R1_H1_R1.H1 := by
  have hs9 : OMA.S_oeis_a152483.IsOddSemiprime 9 := ⟨by decide, by decide +kernel⟩
  have hs15 : OMA.S_oeis_a152483.IsOddSemiprime 15 := ⟨by decide, by decide +kernel⟩
  have hs21 : OMA.S_oeis_a152483.IsOddSemiprime 21 := ⟨by decide, by decide +kernel⟩
  have hs25 : OMA.S_oeis_a152483.IsOddSemiprime 25 := ⟨by decide, by decide +kernel⟩
  have hs33 : OMA.S_oeis_a152483.IsOddSemiprime 33 := ⟨by decide, by decide +kernel⟩
  have hs35 : OMA.S_oeis_a152483.IsOddSemiprime 35 := ⟨by decide, by decide +kernel⟩
  have hs39 : OMA.S_oeis_a152483.IsOddSemiprime 39 := ⟨by decide, by decide +kernel⟩
  have hs49 : OMA.S_oeis_a152483.IsOddSemiprime 49 := ⟨by decide, by decide +kernel⟩
  have hs51 : OMA.S_oeis_a152483.IsOddSemiprime 51 := ⟨by decide, by decide +kernel⟩
  have hs55 : OMA.S_oeis_a152483.IsOddSemiprime 55 := ⟨by decide, by decide +kernel⟩
  have hs57 : OMA.S_oeis_a152483.IsOddSemiprime 57 := ⟨by decide, by decide +kernel⟩
  have hs65 : OMA.S_oeis_a152483.IsOddSemiprime 65 := ⟨by decide, by decide +kernel⟩
  have hs69 : OMA.S_oeis_a152483.IsOddSemiprime 69 := ⟨by decide, by decide +kernel⟩
  have hs77 : OMA.S_oeis_a152483.IsOddSemiprime 77 := ⟨by decide, by decide +kernel⟩
  have hs85 : OMA.S_oeis_a152483.IsOddSemiprime 85 := ⟨by decide, by decide +kernel⟩
  have hs87 : OMA.S_oeis_a152483.IsOddSemiprime 87 := ⟨by decide, by decide +kernel⟩
  have hs91 : OMA.S_oeis_a152483.IsOddSemiprime 91 := ⟨by decide, by decide +kernel⟩
  intro n hle ⟨hn0, ⟨m, hm⟩, hno⟩
  subst hm
  have hm1 : 1 ≤ m := by omega
  have hm50 : m ≤ 50 := by omega
  interval_cases m
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact False.elim (hno ⟨9, 9, hs9, hs9, by norm_num⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact False.elim (hno ⟨9, 15, hs9, hs15, by norm_num⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  · exact False.elim (hno ⟨9, 21, hs9, hs21, by norm_num⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  · exact False.elim (hno ⟨9, 25, hs9, hs25, by norm_num⟩)
  · exact False.elim (hno ⟨15, 21, hs15, hs21, by norm_num⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  · exact False.elim (hno ⟨15, 25, hs15, hs25, by norm_num⟩)
  · exact False.elim (hno ⟨9, 33, hs9, hs33, by norm_num⟩)
  · exact False.elim (hno ⟨9, 35, hs9, hs35, by norm_num⟩)
  · exact False.elim (hno ⟨21, 25, hs21, hs25, by norm_num⟩)
  · exact False.elim (hno ⟨9, 39, hs9, hs39, by norm_num⟩)
  · exact False.elim (hno ⟨15, 35, hs15, hs35, by norm_num⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  · exact False.elim (hno ⟨15, 39, hs15, hs39, by norm_num⟩)
  · exact False.elim (hno ⟨21, 35, hs21, hs35, by norm_num⟩)
  · exact False.elim (hno ⟨9, 49, hs9, hs49, by norm_num⟩)
  · exact False.elim (hno ⟨9, 51, hs9, hs51, by norm_num⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl)))))))))))))))
  · exact False.elim (hno ⟨9, 55, hs9, hs55, by norm_num⟩)
  · exact False.elim (hno ⟨9, 57, hs9, hs57, by norm_num⟩)
  · exact False.elim (hno ⟨33, 35, hs33, hs35, by norm_num⟩)
  · exact False.elim (hno ⟨15, 55, hs15, hs55, by norm_num⟩)
  · exact False.elim (hno ⟨15, 57, hs15, hs57, by norm_num⟩)
  · exact False.elim (hno ⟨9, 65, hs9, hs65, by norm_num⟩)
  · exact False.elim (hno ⟨21, 55, hs21, hs55, by norm_num⟩)
  · exact False.elim (hno ⟨9, 69, hs9, hs69, by norm_num⟩)
  · exact False.elim (hno ⟨15, 65, hs15, hs65, by norm_num⟩)
  · exact False.elim (hno ⟨25, 57, hs25, hs57, by norm_num⟩)
  · exact False.elim (hno ⟨15, 69, hs15, hs69, by norm_num⟩)
  · exact False.elim (hno ⟨9, 77, hs9, hs77, by norm_num⟩)
  · exact False.elim (hno ⟨33, 55, hs33, hs55, by norm_num⟩)
  · exact False.elim (hno ⟨21, 69, hs21, hs69, by norm_num⟩)
  · exact False.elim (hno ⟨15, 77, hs15, hs77, by norm_num⟩)
  · exact False.elim (hno ⟨9, 85, hs9, hs85, by norm_num⟩)
  · exact False.elim (hno ⟨9, 87, hs9, hs87, by norm_num⟩)
  · exact False.elim (hno ⟨21, 77, hs21, hs77, by norm_num⟩)
  · exact False.elim (hno ⟨9, 91, hs9, hs91, by norm_num⟩)
