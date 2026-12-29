import OMAReductions.R_oeis_a351927_R1_H2_R1_H1_R1

-- Source: https://oeis.org/A351927
-- Credit: @PythonProgrammer77
-- Stop at the leading 1. A lower ternary 1 rules out all binary lists.
private def bad267 : ℕ → ℕ → Bool
  | 0, _ => false
  | j + 1, x => if x ≤ 1 then false else if x % 3 = 1 then true else bad267 j (x/3)

private theorem digits267 (L : List ℕ) (h : ∀ d ∈ L, d ≤ 1) (j : ℕ) :
    bad267 j (3 ^ L.length + 2 * Nat.ofDigits 3 L) = false := by
  induction L generalizing j with
  | nil => cases j <;> rfl
  | cons d L ih =>
    cases j with
    | zero => rfl
    | succ j =>
      have hd := h d (by simp)
      have ht := ih (fun a ha => h a (by simp [ha])) j
      rw [bad267, List.length_cons, pow_succ, Nat.ofDigits_cons]
      split
      · rfl
      split
      · omega
      convert ht using 2
      omega

set_option maxRecDepth 4096 in
private theorem scan267 :
    ∀ m : Fin 301, 28 ≤ m.val → ∀ r ∈ [13,16,22,25],
      let x := 2 * 4 ^ m.val + 27 - 2 * r
      x % 27 ≠ 0 ∨ bad267 15 (x / 27) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a351927_R1_H2_R1_H1_R1.H1 := by
  intro m r hm L lo hr h eq
  have ht := scan267 ⟨m, by omega⟩ lo r hr
  change (2 * 4 ^ m + 27 - 2 * r) % 27 ≠ 0 ∨
    bad267 15 ((2 * 4 ^ m + 27 - 2 * r) / 27) = true at ht
  rw [eq, Nat.add_sub_cancel, Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by decide),
    digits267 L h] at ht
  simp at ht
