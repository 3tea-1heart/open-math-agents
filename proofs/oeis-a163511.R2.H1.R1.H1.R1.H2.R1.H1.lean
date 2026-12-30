import OMAReductions.R_oeis_a163511_R2_H1_R1_H1_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a163511

private lemma betweenFifths (v b : ℕ) (h : b^5 < v ∧ v < (b+1)^5) (y : ℕ) : v ≠ y^5 := by
  intro e
  rcases le_or_gt y b with h' | h'
  · exact h.1.not_ge (e ▸ Nat.pow_le_pow_left h' 5)
  · exact h.2.not_ge (e ▸ Nat.pow_le_pow_left h' 5)

set_option maxRecDepth 4096 in
private lemma eligible : ∀ i : Fin 300,
    let u := i.val + 301
    u % 2 = 1 → u % 31 ∈ [7,14,19,25,28] → u ∈ [307, 317, 329, 335, 355, 369, 379, 391, 397, 417, 431, 441, 453, 459, 479, 493, 503, 515, 521, 541, 555, 565, 577, 583] := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem OMA.solution : OMA.R_oeis_a163511_R2_H1_R1_H1_R1_H2_R1.H1 := by
  intro u y lo hi _ odd residue _ _ _
  have mem : u ∈ [307, 317, 329, 335, 355, 369, 379, 391, 397, 417, 431, 441, 453, 459, 479, 493, 503, 515, 521, 541, 555, 565, 577, 583] := by
    have e : u - 301 + 301 = u := by omega
    have z := eligible ⟨u-301, by omega⟩
    simp only [e] at z
    apply z
    · exact Nat.odd_iff.mp odd
    · simpa using residue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact betweenFifths (a (307^5)) 295687 (by decide +kernel) y
  · exact betweenFifths (a (317^5)) 1853165 (by decide +kernel) y
  · exact betweenFifths (a (329^5)) 3120739 (by decide +kernel) y
  · exact betweenFifths (a (335^5)) 666334 (by decide +kernel) y
  · exact betweenFifths (a (355^5)) 992490 (by decide +kernel) y
  · exact betweenFifths (a (369^5)) 898392 (by decide +kernel) y
  · exact betweenFifths (a (379^5)) 2661425 (by decide +kernel) y
  · exact betweenFifths (a (391^5)) 27901269 (by decide +kernel) y
  · exact betweenFifths (a (397^5)) 20833359 (by decide +kernel) y
  · exact betweenFifths (a (417^5)) 288764 (by decide +kernel) y
  · exact betweenFifths (a (431^5)) 2560733 (by decide +kernel) y
  · exact betweenFifths (a (441^5)) 953112 (by decide +kernel) y
  · exact betweenFifths (a (453^5)) 32901958 (by decide +kernel) y
  · exact betweenFifths (a (459^5)) 78579552 (by decide +kernel) y
  · exact betweenFifths (a (479^5)) 418163 (by decide +kernel) y
  · exact betweenFifths (a (493^5)) 9740915 (by decide +kernel) y
  · exact betweenFifths (a (503^5)) 2394825 (by decide +kernel) y
  · exact betweenFifths (a (515^5)) 27168382 (by decide +kernel) y
  · exact betweenFifths (a (521^5)) 13105722 (by decide +kernel) y
  · exact betweenFifths (a (541^5)) 9265667 (by decide +kernel) y
  · exact betweenFifths (a (555^5)) 4281761 (by decide +kernel) y
  · exact betweenFifths (a (565^5)) 1290813 (by decide +kernel) y
  · exact betweenFifths (a (577^5)) 2097902 (by decide +kernel) y
  · exact betweenFifths (a (583^5)) 39145539 (by decide +kernel) y
